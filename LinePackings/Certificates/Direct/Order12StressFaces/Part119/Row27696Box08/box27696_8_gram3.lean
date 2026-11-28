module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box08.Bounds

/-! # Gram checks for row 27696 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_8_gram3_run0 : Option (Grid 12) := box27696_8_gram3_run0Rows.map Grid.ofRows
private theorem box27696_8_gram3_run0_eq : (box27696_8_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_8_gram3_run0 := by decide +kernel

private theorem box27696_8_gram3_run : box27696_8_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_8_gram3_run0 :=
  box27696_8_gram3_run0_eq

private def box27696_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram3_run0 0 0 7 11 (-67727596127337) false).map Grid.toRows)
private def box27696_8_gram3_left : Option (Grid 12) := box27696_8_gram3_leftRows.map Grid.ofRows
private theorem box27696_8_gram3_left_eq : splitChild? row27696Orientation.signs box27696_8_gram3_run0 0 0 7 11 (-67727596127337) false = box27696_8_gram3_left := by decide +kernel

private def box27696_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram3_run0 0 0 7 11 (-67727596127337) true).map Grid.toRows)
private def box27696_8_gram3_right : Option (Grid 12) := box27696_8_gram3_rightRows.map Grid.ofRows
private theorem box27696_8_gram3_right_eq : splitChild? row27696Orientation.signs box27696_8_gram3_run0 0 0 7 11 (-67727596127337) true = box27696_8_gram3_right := by decide +kernel

private def box27696_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397))).map Grid.toRows)
private def box27696_8_gram4_run0 : Option (Grid 12) := box27696_8_gram4_run0Rows.map Grid.ofRows
private theorem box27696_8_gram4_run0_eq : (box27696_8_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397)) = box27696_8_gram4_run0 := by decide +kernel

private theorem box27696_8_gram4_run : box27696_8_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397) = box27696_8_gram4_run0 :=
  box27696_8_gram4_run0_eq

private def box27696_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram4_run0 0 0 6 7 (60982866599303) false).map Grid.toRows)
private def box27696_8_gram4_left : Option (Grid 12) := box27696_8_gram4_leftRows.map Grid.ofRows
private theorem box27696_8_gram4_left_eq : splitChild? row27696Orientation.signs box27696_8_gram4_run0 0 0 6 7 (60982866599303) false = box27696_8_gram4_left := by decide +kernel

private def box27696_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram4_run0 0 0 6 7 (60982866599303) true).map Grid.toRows)
private def box27696_8_gram4_right : Option (Grid 12) := box27696_8_gram4_rightRows.map Grid.ofRows
private theorem box27696_8_gram4_right_eq : splitChild? row27696Orientation.signs box27696_8_gram4_run0 0 0 6 7 (60982866599303) true = box27696_8_gram4_right := by decide +kernel

private def box27696_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376))).map Grid.toRows)
private def box27696_8_gram5_run0 : Option (Grid 12) := box27696_8_gram5_run0Rows.map Grid.ofRows
private theorem box27696_8_gram5_run0_eq : (box27696_8_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376)) = box27696_8_gram5_run0 := by decide +kernel

private theorem box27696_8_gram5_run : box27696_8_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376) = box27696_8_gram5_run0 :=
  box27696_8_gram5_run0_eq

private def box27696_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram5_run0 0 0 7 11 (-89932690760049) false).map Grid.toRows)
private def box27696_8_gram5_left : Option (Grid 12) := box27696_8_gram5_leftRows.map Grid.ofRows
private theorem box27696_8_gram5_left_eq : splitChild? row27696Orientation.signs box27696_8_gram5_run0 0 0 7 11 (-89932690760049) false = box27696_8_gram5_left := by decide +kernel

private def box27696_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram5_run0 0 0 7 11 (-89932690760049) true).map Grid.toRows)
private def box27696_8_gram5_right : Option (Grid 12) := box27696_8_gram5_rightRows.map Grid.ofRows
private theorem box27696_8_gram5_right_eq : splitChild? row27696Orientation.signs box27696_8_gram5_run0 0 0 7 11 (-89932690760049) true = box27696_8_gram5_right := by decide +kernel

private def box27696_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram5_left.bind (run row27696Orientation.signs 32 0x917471639753915375ba73b8b58795b6b396b576537673859185618563759853865385ba75ba73b8b5a7b3a7b587a365756385ba75baa3b873b8a8b7a6b7b376))).map Grid.toRows)
private def box27696_8_gram6_run0 : Option (Grid 12) := box27696_8_gram6_run0Rows.map Grid.ofRows
private theorem box27696_8_gram6_run0_eq : (box27696_8_gram5_left.bind (run row27696Orientation.signs 32 0x917471639753915375ba73b8b58795b6b396b576537673859185618563759853865385ba75ba73b8b5a7b3a7b587a365756385ba75baa3b873b8a8b7a6b7b376)) = box27696_8_gram6_run0 := by decide +kernel

private theorem box27696_8_gram6_run : box27696_8_gram5_left.bind (run row27696Orientation.signs 32 0x917471639753915375ba73b8b58795b6b396b576537673859185618563759853865385ba75ba73b8b5a7b3a7b587a365756385ba75baa3b873b8a8b7a6b7b376) = box27696_8_gram6_run0 :=
  box27696_8_gram6_run0_eq

def box27696_8_gram6 : Tree 12 := .close 32 0x917471639753915375ba73b8b58795b6b396b576537673859185618563759853865385ba75ba73b8b5a7b3a7b587a365756385ba75baa3b873b8a8b7a6b7b376
private theorem box27696_8_gram6_checked : box27696_8_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram6_run (by decide +kernel)

private def box27696_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram5_right.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b5935083986385639853865385ba63b973b895b65386b576b37675a3b593a073807376ba85ba63b973b895b6b5a6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376))).map Grid.toRows)
private def box27696_8_gram7_run0 : Option (Grid 12) := box27696_8_gram7_run0Rows.map Grid.ofRows
private theorem box27696_8_gram7_run0_eq : (box27696_8_gram5_right.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b5935083986385639853865385ba63b973b895b65386b576b37675a3b593a073807376ba85ba63b973b895b6b5a6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376)) = box27696_8_gram7_run0 := by decide +kernel

private def box27696_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram7_run0.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b593508398638563))).map Grid.toRows)
private def box27696_8_gram7_run32 : Option (Grid 12) := box27696_8_gram7_run32Rows.map Grid.ofRows
private theorem box27696_8_gram7_run32_eq : (box27696_8_gram7_run0.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b593508398638563)) = box27696_8_gram7_run32 := by decide +kernel

private def box27696_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram7_run32.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185))).map Grid.toRows)
private def box27696_8_gram7_run64 : Option (Grid 12) := box27696_8_gram7_run64Rows.map Grid.ofRows
private theorem box27696_8_gram7_run64_eq : (box27696_8_gram7_run32.bind (run row27696Orientation.signs 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185)) = box27696_8_gram7_run64 := by decide +kernel

private theorem box27696_8_gram7_run : box27696_8_gram5_right.bind (run row27696Orientation.signs 96 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b5935083986385639853865385ba63b973b895b65386b576b37675a3b593a073807376ba85ba63b973b895b6b5a6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376) = box27696_8_gram7_run64 :=
  run_from_eq row27696Orientation.signs 32 64 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b5935083986385639853865385ba63b973b895b65386b576b37675a3b593a073807376ba85ba63b973b895b6b5a6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376 box27696_8_gram7_run0_eq (run_from_eq row27696Orientation.signs 32 32 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b593508398638563 box27696_8_gram7_run32_eq (box27696_8_gram7_run64_eq))

def box27696_8_gram7 : Tree 12 := .close 96 0x71957594917497545493756375815481437185ba71b884a743a795b6b576b1766185719475a3b593b19385ba73b8a4b797b695b65386b576817691a5b3956185a175a3657194917475a3b593a193856375638653a49076ba85ba63b973b8a098a6b7a9b697b695b653867186b576b395a0959185618575a3b5935083986385639853865385ba63b973b895b65386b576b37675a3b593a073807376ba85ba63b973b895b6b5a6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376
private theorem box27696_8_gram7_checked : box27696_8_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram7_run (by decide +kernel)

def box27696_8_gram5 : Tree 12 := .split 8 0xa673a395a365b593a3b8a6877386b376 7 11 (-89932690760049) box27696_8_gram6 box27696_8_gram7
private theorem box27696_8_gram5_checked : box27696_8_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram5_run box27696_8_gram5_left_eq box27696_8_gram5_right_eq box27696_8_gram6_checked box27696_8_gram7_checked

private def box27696_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576))).map Grid.toRows)
private def box27696_8_gram8_run0 : Option (Grid 12) := box27696_8_gram8_run0Rows.map Grid.ofRows
private theorem box27696_8_gram8_run0_eq : (box27696_8_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576)) = box27696_8_gram8_run0 := by decide +kernel

private theorem box27696_8_gram8_run : box27696_8_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576) = box27696_8_gram8_run0 :=
  box27696_8_gram8_run0_eq

private def box27696_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram8_run0 0 0 7 11 (-89932690760049) false).map Grid.toRows)
private def box27696_8_gram8_left : Option (Grid 12) := box27696_8_gram8_leftRows.map Grid.ofRows
private theorem box27696_8_gram8_left_eq : splitChild? row27696Orientation.signs box27696_8_gram8_run0 0 0 7 11 (-89932690760049) false = box27696_8_gram8_left := by decide +kernel

private def box27696_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram8_run0 0 0 7 11 (-89932690760049) true).map Grid.toRows)
private def box27696_8_gram8_right : Option (Grid 12) := box27696_8_gram8_rightRows.map Grid.ofRows
private theorem box27696_8_gram8_right_eq : splitChild? row27696Orientation.signs box27696_8_gram8_run0 0 0 7 11 (-89932690760049) true = box27696_8_gram8_right := by decide +kernel

private def box27696_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram8_left.bind (run row27696Orientation.signs 15 0xa1865073a65370626031a3b873b86185b365985385ba75baa8b7a6b7b576))).map Grid.toRows)
private def box27696_8_gram9_run0 : Option (Grid 12) := box27696_8_gram9_run0Rows.map Grid.ofRows
private theorem box27696_8_gram9_run0_eq : (box27696_8_gram8_left.bind (run row27696Orientation.signs 15 0xa1865073a65370626031a3b873b86185b365985385ba75baa8b7a6b7b576)) = box27696_8_gram9_run0 := by decide +kernel

private theorem box27696_8_gram9_run : box27696_8_gram8_left.bind (run row27696Orientation.signs 15 0xa1865073a65370626031a3b873b86185b365985385ba75baa8b7a6b7b576) = box27696_8_gram9_run0 :=
  box27696_8_gram9_run0_eq

private def box27696_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram9_run0 0 0 6 7 (79815596467998) false).map Grid.toRows)
private def box27696_8_gram9_left : Option (Grid 12) := box27696_8_gram9_leftRows.map Grid.ofRows
private theorem box27696_8_gram9_left_eq : splitChild? row27696Orientation.signs box27696_8_gram9_run0 0 0 6 7 (79815596467998) false = box27696_8_gram9_left := by decide +kernel

private def box27696_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram9_run0 0 0 6 7 (79815596467998) true).map Grid.toRows)
private def box27696_8_gram9_right : Option (Grid 12) := box27696_8_gram9_rightRows.map Grid.ofRows
private theorem box27696_8_gram9_right_eq : splitChild? row27696Orientation.signs box27696_8_gram9_run0 0 0 6 7 (79815596467998) true = box27696_8_gram9_right := by decide +kernel

private def box27696_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram9_left.bind (run row27696Orientation.signs 16 0xb58775ba73b8b3a7b58775bab58775bab58775bab587a395a36575baa687b587))).map Grid.toRows)
private def box27696_8_gram10_run0 : Option (Grid 12) := box27696_8_gram10_run0Rows.map Grid.ofRows
private theorem box27696_8_gram10_run0_eq : (box27696_8_gram9_left.bind (run row27696Orientation.signs 16 0xb58775ba73b8b3a7b58775bab58775bab58775bab587a395a36575baa687b587)) = box27696_8_gram10_run0 := by decide +kernel

private theorem box27696_8_gram10_run : box27696_8_gram9_left.bind (run row27696Orientation.signs 16 0xb58775ba73b8b3a7b58775bab58775bab58775bab587a395a36575baa687b587) = box27696_8_gram10_run0 :=
  box27696_8_gram10_run0_eq

private def box27696_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram10_run0 0 0 7 11 (-101035238076405) false).map Grid.toRows)
private def box27696_8_gram10_left : Option (Grid 12) := box27696_8_gram10_leftRows.map Grid.ofRows
private theorem box27696_8_gram10_left_eq : splitChild? row27696Orientation.signs box27696_8_gram10_run0 0 0 7 11 (-101035238076405) false = box27696_8_gram10_left := by decide +kernel

private def box27696_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram10_run0 0 0 7 11 (-101035238076405) true).map Grid.toRows)
private def box27696_8_gram10_right : Option (Grid 12) := box27696_8_gram10_rightRows.map Grid.ofRows
private theorem box27696_8_gram10_right_eq : splitChild? row27696Orientation.signs box27696_8_gram10_run0 0 0 7 11 (-101035238076405) true = box27696_8_gram10_right := by decide +kernel

private def box27696_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram10_left.bind (run row27696Orientation.signs 21 0x539885a798b695b698a6b5a686a5a68586a3a673856375639853a65363b985a9a3b873b8b3a8a8b786b7))).map Grid.toRows)
private def box27696_8_gram11_run0 : Option (Grid 12) := box27696_8_gram11_run0Rows.map Grid.ofRows
private theorem box27696_8_gram11_run0_eq : (box27696_8_gram10_left.bind (run row27696Orientation.signs 21 0x539885a798b695b698a6b5a686a5a68586a3a673856375639853a65363b985a9a3b873b8b3a8a8b786b7)) = box27696_8_gram11_run0 := by decide +kernel

private theorem box27696_8_gram11_run : box27696_8_gram10_left.bind (run row27696Orientation.signs 21 0x539885a798b695b698a6b5a686a5a68586a3a673856375639853a65363b985a9a3b873b8b3a8a8b786b7) = box27696_8_gram11_run0 :=
  box27696_8_gram11_run0_eq

def box27696_8_gram11 : Tree 12 := .close 21 0x539885a798b695b698a6b5a686a5a68586a3a673856375639853a65363b985a9a3b873b8b3a8a8b786b7
private theorem box27696_8_gram11_checked : box27696_8_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram11_run (by decide +kernel)

private def box27696_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram10_right.bind (run row27696Orientation.signs 32 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587a9b69586a386b57698a5a895a395a985648563856185856375639853a653a4b285ba75ba53a9a3b873b8b3a8a8b7a6b786b7a4b7a2b742b7b3a795b6b576b276))).map Grid.toRows)
private def box27696_8_gram12_run0 : Option (Grid 12) := box27696_8_gram12_run0Rows.map Grid.ofRows
private theorem box27696_8_gram12_run0_eq : (box27696_8_gram10_right.bind (run row27696Orientation.signs 32 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587a9b69586a386b57698a5a895a395a985648563856185856375639853a653a4b285ba75ba53a9a3b873b8b3a8a8b7a6b786b7a4b7a2b742b7b3a795b6b576b276)) = box27696_8_gram12_run0 := by decide +kernel

private def box27696_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram12_run0.bind (run row27696Orientation.signs 23 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587))).map Grid.toRows)
private def box27696_8_gram12_run32 : Option (Grid 12) := box27696_8_gram12_run32Rows.map Grid.ofRows
private theorem box27696_8_gram12_run32_eq : (box27696_8_gram12_run0.bind (run row27696Orientation.signs 23 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587)) = box27696_8_gram12_run32 := by decide +kernel

private theorem box27696_8_gram12_run : box27696_8_gram10_right.bind (run row27696Orientation.signs 55 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587a9b69586a386b57698a5a895a395a985648563856185856375639853a653a4b285ba75ba53a9a3b873b8b3a8a8b7a6b786b7a4b7a2b742b7b3a795b6b576b276) = box27696_8_gram12_run32 :=
  run_from_eq row27696Orientation.signs 32 23 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587a9b69586a386b57698a5a895a395a985648563856185856375639853a653a4b285ba75ba53a9a3b873b8b3a8a8b7a6b786b7a4b7a2b742b7b3a795b6b576b276 box27696_8_gram12_run0_eq (box27696_8_gram12_run32_eq)

def box27696_8_gram12 : Tree 12 := .close 55 0x7195978591857185957491747164975475638163716398539753548175ba85a953a973b8b3a86498549884a7b587a9b69586a386b57698a5a895a395a985648563856185856375639853a653a4b285ba75ba53a9a3b873b8b3a8a8b7a6b786b7a4b7a2b742b7b3a795b6b576b276
private theorem box27696_8_gram12_checked : box27696_8_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram12_run (by decide +kernel)

def box27696_8_gram10 : Tree 12 := .split 16 0xb58775ba73b8b3a7b58775bab58775bab58775bab587a395a36575baa687b587 7 11 (-101035238076405) box27696_8_gram11 box27696_8_gram12
private theorem box27696_8_gram10_checked : box27696_8_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram10_run box27696_8_gram10_left_eq box27696_8_gram10_right_eq box27696_8_gram11_checked box27696_8_gram12_checked

private def box27696_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram9_right.bind (run row27696Orientation.signs 32 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a7327673b8b3a7a3b873b8b3a7a28782765276a395a365a49021303210a09882b752969276a695a095987582618051213075ba97b695b6b57632765073a0727062a051))).map Grid.toRows)
private def box27696_8_gram13_run0 : Option (Grid 12) := box27696_8_gram13_run0Rows.map Grid.ofRows
private theorem box27696_8_gram13_run0_eq : (box27696_8_gram9_right.bind (run row27696Orientation.signs 32 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a7327673b8b3a7a3b873b8b3a7a28782765276a395a365a49021303210a09882b752969276a695a095987582618051213075ba97b695b6b57632765073a0727062a051)) = box27696_8_gram13_run0 := by decide +kernel

private def box27696_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram13_run0.bind (run row27696Orientation.signs 26 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a73276))).map Grid.toRows)
private def box27696_8_gram13_run32 : Option (Grid 12) := box27696_8_gram13_run32Rows.map Grid.ofRows
private theorem box27696_8_gram13_run32_eq : (box27696_8_gram13_run0.bind (run row27696Orientation.signs 26 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a73276)) = box27696_8_gram13_run32 := by decide +kernel

private theorem box27696_8_gram13_run : box27696_8_gram9_right.bind (run row27696Orientation.signs 58 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a7327673b8b3a7a3b873b8b3a7a28782765276a395a365a49021303210a09882b752969276a695a095987582618051213075ba97b695b6b57632765073a0727062a051) = box27696_8_gram13_run32 :=
  run_from_eq row27696Orientation.signs 32 26 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a7327673b8b3a7a3b873b8b3a7a28782765276a395a365a49021303210a09882b752969276a695a095987582618051213075ba97b695b6b57632765073a0727062a051 box27696_8_gram13_run0_eq (box27696_8_gram13_run32_eq)

private def box27696_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram13_run32 0 0 7 11 (-101035238076405) false).map Grid.toRows)
private def box27696_8_gram13_left : Option (Grid 12) := box27696_8_gram13_leftRows.map Grid.ofRows
private theorem box27696_8_gram13_left_eq : splitChild? row27696Orientation.signs box27696_8_gram13_run32 0 0 7 11 (-101035238076405) false = box27696_8_gram13_left := by decide +kernel

private def box27696_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram13_run32 0 0 7 11 (-101035238076405) true).map Grid.toRows)
private def box27696_8_gram13_right : Option (Grid 12) := box27696_8_gram13_rightRows.map Grid.ofRows
private theorem box27696_8_gram13_right_eq : splitChild? row27696Orientation.signs box27696_8_gram13_run32 0 0 7 11 (-101035238076405) true = box27696_8_gram13_right := by decide +kernel

private def box27696_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram13_left.bind (run row27696Orientation.signs 20 0xa386a6958695a395a985a965a683957385639853865375ba85a973b8b3a863a8a8b7a6b797b6b576))).map Grid.toRows)
private def box27696_8_gram14_run0 : Option (Grid 12) := box27696_8_gram14_run0Rows.map Grid.ofRows
private theorem box27696_8_gram14_run0_eq : (box27696_8_gram13_left.bind (run row27696Orientation.signs 20 0xa386a6958695a395a985a965a683957385639853865375ba85a973b8b3a863a8a8b7a6b797b6b576)) = box27696_8_gram14_run0 := by decide +kernel

private theorem box27696_8_gram14_run : box27696_8_gram13_left.bind (run row27696Orientation.signs 20 0xa386a6958695a395a985a965a683957385639853865375ba85a973b8b3a863a8a8b7a6b797b6b576) = box27696_8_gram14_run0 :=
  box27696_8_gram14_run0_eq

def box27696_8_gram14 : Tree 12 := .close 20 0xa386a6958695a395a985a965a683957385639853865375ba85a973b8b3a863a8a8b7a6b797b6b576
private theorem box27696_8_gram14_checked : box27696_8_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram14_run (by decide +kernel)

private def box27696_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram13_right.bind (run row27696Orientation.signs 32 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2706254816031403153212130321032a982b784a743a7a287b296618592a385632130321085ba63b9a3b873b8b3a8a8b7a4b782b7a287b296327692a321303210))).map Grid.toRows)
private def box27696_8_gram15_run0 : Option (Grid 12) := box27696_8_gram15_run0Rows.map Grid.ofRows
private theorem box27696_8_gram15_run0_eq : (box27696_8_gram13_right.bind (run row27696Orientation.signs 32 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2706254816031403153212130321032a982b784a743a7a287b296618592a385632130321085ba63b9a3b873b8b3a8a8b7a4b782b7a287b296327692a321303210)) = box27696_8_gram15_run0 := by decide +kernel

private def box27696_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram15_run0.bind (run row27696Orientation.signs 32 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2))).map Grid.toRows)
private def box27696_8_gram15_run32 : Option (Grid 12) := box27696_8_gram15_run32Rows.map Grid.ofRows
private theorem box27696_8_gram15_run32_eq : (box27696_8_gram15_run0.bind (run row27696Orientation.signs 32 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2)) = box27696_8_gram15_run32 := by decide +kernel

private def box27696_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram15_run32.bind (run row27696Orientation.signs 26 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a092716290315321974021303210))).map Grid.toRows)
private def box27696_8_gram15_run64 : Option (Grid 12) := box27696_8_gram15_run64Rows.map Grid.ofRows
private theorem box27696_8_gram15_run64_eq : (box27696_8_gram15_run32.bind (run row27696Orientation.signs 26 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a092716290315321974021303210)) = box27696_8_gram15_run64 := by decide +kernel

private theorem box27696_8_gram15_run : box27696_8_gram13_right.bind (run row27696Orientation.signs 90 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2706254816031403153212130321032a982b784a743a7a287b296618592a385632130321085ba63b9a3b873b8b3a8a8b7a4b782b7a287b296327692a321303210) = box27696_8_gram15_run64 :=
  run_from_eq row27696Orientation.signs 32 58 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2706254816031403153212130321032a982b784a743a7a287b296618592a385632130321085ba63b9a3b873b8b3a8a8b7a4b782b7a287b296327692a321303210 box27696_8_gram15_run0_eq (run_from_eq row27696Orientation.signs 32 26 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2 box27696_8_gram15_run32_eq (box27696_8_gram15_run64_eq))

def box27696_8_gram15 : Tree 12 := .close 90 0xb1a2b192a152523192a02130321052a932a9b1a7b2969276a395a095917492a3a1939753a9b2a09271629031532197402130321032a973b8b3a8a287b296927691a5a3957094a174917492a39753a9b271624031532197402130321032a973b8b3a882b7a287b296a3954395709492a39753a9b2706254816031403153212130321032a982b784a743a7a287b296618592a385632130321085ba63b9a3b873b8b3a8a8b7a4b782b7a287b296327692a321303210
private theorem box27696_8_gram15_checked : box27696_8_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram15_run (by decide +kernel)

def box27696_8_gram13 : Tree 12 := .split 58 0x73b882b7b3a7b296327692a32130321073b8b3a732762130321073b8b3a732762130321073b8b3a732762130321073b8b3a7327673b8b3a7a3b873b8b3a7a28782765276a395a365a49021303210a09882b752969276a695a095987582618051213075ba97b695b6b57632765073a0727062a051 7 11 (-101035238076405) box27696_8_gram14 box27696_8_gram15
private theorem box27696_8_gram13_checked : box27696_8_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram13_run box27696_8_gram13_left_eq box27696_8_gram13_right_eq box27696_8_gram14_checked box27696_8_gram15_checked

def box27696_8_gram9 : Tree 12 := .split 15 0xa1865073a65370626031a3b873b86185b365985385ba75baa8b7a6b7b576 6 7 (79815596467998) box27696_8_gram10 box27696_8_gram13
private theorem box27696_8_gram9_checked : box27696_8_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram9_run box27696_8_gram9_left_eq box27696_8_gram9_right_eq box27696_8_gram10_checked box27696_8_gram13_checked

private def box27696_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram8_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7))).map Grid.toRows)
private def box27696_8_gram16_run0 : Option (Grid 12) := box27696_8_gram16_run0Rows.map Grid.ofRows
private theorem box27696_8_gram16_run0_eq : (box27696_8_gram8_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7)) = box27696_8_gram16_run0 := by decide +kernel

private theorem box27696_8_gram16_run : box27696_8_gram8_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7) = box27696_8_gram16_run0 :=
  box27696_8_gram16_run0_eq

private def box27696_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram16_run0 0 0 6 7 (79815596467998) false).map Grid.toRows)
private def box27696_8_gram16_left : Option (Grid 12) := box27696_8_gram16_leftRows.map Grid.ofRows
private theorem box27696_8_gram16_left_eq : splitChild? row27696Orientation.signs box27696_8_gram16_run0 0 0 6 7 (79815596467998) false = box27696_8_gram16_left := by decide +kernel

private def box27696_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram16_run0 0 0 6 7 (79815596467998) true).map Grid.toRows)
private def box27696_8_gram16_right : Option (Grid 12) := box27696_8_gram16_rightRows.map Grid.ofRows
private theorem box27696_8_gram16_right_eq : splitChild? row27696Orientation.signs box27696_8_gram16_run0 0 0 6 7 (79815596467998) true = box27696_8_gram16_right := by decide +kernel

private def box27696_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram16_left.bind (run row27696Orientation.signs 8 0x60727094a4b282ba42b797b67386b276))).map Grid.toRows)
private def box27696_8_gram17_run0 : Option (Grid 12) := box27696_8_gram17_run0Rows.map Grid.ofRows
private theorem box27696_8_gram17_run0_eq : (box27696_8_gram16_left.bind (run row27696Orientation.signs 8 0x60727094a4b282ba42b797b67386b276)) = box27696_8_gram17_run0 := by decide +kernel

private theorem box27696_8_gram17_run : box27696_8_gram16_left.bind (run row27696Orientation.signs 8 0x60727094a4b282ba42b797b67386b276) = box27696_8_gram17_run0 :=
  box27696_8_gram17_run0_eq

private def box27696_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram17_run0 0 0 7 11 (-78830143443693) false).map Grid.toRows)
private def box27696_8_gram17_left : Option (Grid 12) := box27696_8_gram17_leftRows.map Grid.ofRows
private theorem box27696_8_gram17_left_eq : splitChild? row27696Orientation.signs box27696_8_gram17_run0 0 0 7 11 (-78830143443693) false = box27696_8_gram17_left := by decide +kernel

private def box27696_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram17_run0 0 0 7 11 (-78830143443693) true).map Grid.toRows)
private def box27696_8_gram17_right : Option (Grid 12) := box27696_8_gram17_rightRows.map Grid.ofRows
private theorem box27696_8_gram17_right_eq : splitChild? row27696Orientation.signs box27696_8_gram17_run0 0 0 7 11 (-78830143443693) true = box27696_8_gram17_right := by decide +kernel

private def box27696_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram17_left.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b074907460724031b4909740b076439570949074b07370625481403185ba84a743a795b6b5a67386b076a3656083a6538072a3b8a8b7a6b786b7a4b782b7b376))).map Grid.toRows)
private def box27696_8_gram18_run0 : Option (Grid 12) := box27696_8_gram18_run0Rows.map Grid.ofRows
private theorem box27696_8_gram18_run0_eq : (box27696_8_gram17_left.bind (run row27696Orientation.signs 32 0x762060b9b096709690767094b074907460724031b4909740b076439570949074b07370625481403185ba84a743a795b6b5a67386b076a3656083a6538072a3b8a8b7a6b786b7a4b782b7b376)) = box27696_8_gram18_run0 := by decide +kernel

private def box27696_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram18_run0.bind (run row27696Orientation.signs 6 0x762060b9b096709690767094))).map Grid.toRows)
private def box27696_8_gram18_run32 : Option (Grid 12) := box27696_8_gram18_run32Rows.map Grid.ofRows
private theorem box27696_8_gram18_run32_eq : (box27696_8_gram18_run0.bind (run row27696Orientation.signs 6 0x762060b9b096709690767094)) = box27696_8_gram18_run32 := by decide +kernel

private theorem box27696_8_gram18_run : box27696_8_gram17_left.bind (run row27696Orientation.signs 38 0x762060b9b096709690767094b074907460724031b4909740b076439570949074b07370625481403185ba84a743a795b6b5a67386b076a3656083a6538072a3b8a8b7a6b786b7a4b782b7b376) = box27696_8_gram18_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x762060b9b096709690767094b074907460724031b4909740b076439570949074b07370625481403185ba84a743a795b6b5a67386b076a3656083a6538072a3b8a8b7a6b786b7a4b782b7b376 box27696_8_gram18_run0_eq (box27696_8_gram18_run32_eq)

def box27696_8_gram18 : Tree 12 := .close 38 0x762060b9b096709690767094b074907460724031b4909740b076439570949074b07370625481403185ba84a743a795b6b5a67386b076a3656083a6538072a3b8a8b7a6b786b7a4b782b7b376
private theorem box27696_8_gram18_checked : box27696_8_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram18_run (by decide +kernel)

private def box27696_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram17_right.bind (run row27696Orientation.signs 25 0x90b6b096b074907460737063b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b782b797b6b376))).map Grid.toRows)
private def box27696_8_gram19_run0 : Option (Grid 12) := box27696_8_gram19_run0Rows.map Grid.ofRows
private theorem box27696_8_gram19_run0_eq : (box27696_8_gram17_right.bind (run row27696Orientation.signs 25 0x90b6b096b074907460737063b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b782b797b6b376)) = box27696_8_gram19_run0 := by decide +kernel

private theorem box27696_8_gram19_run : box27696_8_gram17_right.bind (run row27696Orientation.signs 25 0x90b6b096b074907460737063b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b782b797b6b376) = box27696_8_gram19_run0 :=
  box27696_8_gram19_run0_eq

def box27696_8_gram19 : Tree 12 := .close 25 0x90b6b096b074907460737063b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b782b797b6b376
private theorem box27696_8_gram19_checked : box27696_8_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram19_run (by decide +kernel)

def box27696_8_gram17 : Tree 12 := .split 8 0x60727094a4b282ba42b797b67386b276 7 11 (-78830143443693) box27696_8_gram18 box27696_8_gram19
private theorem box27696_8_gram17_checked : box27696_8_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram17_run box27696_8_gram17_left_eq box27696_8_gram17_right_eq box27696_8_gram18_checked box27696_8_gram19_checked

private def box27696_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram16_right.bind (run row27696Orientation.signs 20 0x7162213032102130321021303210a4b22130a287327682b77386618585ba82ba86b742b7b276b176))).map Grid.toRows)
private def box27696_8_gram20_run0 : Option (Grid 12) := box27696_8_gram20_run0Rows.map Grid.ofRows
private theorem box27696_8_gram20_run0_eq : (box27696_8_gram16_right.bind (run row27696Orientation.signs 20 0x7162213032102130321021303210a4b22130a287327682b77386618585ba82ba86b742b7b276b176)) = box27696_8_gram20_run0 := by decide +kernel

private theorem box27696_8_gram20_run : box27696_8_gram16_right.bind (run row27696Orientation.signs 20 0x7162213032102130321021303210a4b22130a287327682b77386618585ba82ba86b742b7b276b176) = box27696_8_gram20_run0 :=
  box27696_8_gram20_run0_eq

private def box27696_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram20_run0 0 0 7 11 (-78830143443693) false).map Grid.toRows)
private def box27696_8_gram20_left : Option (Grid 12) := box27696_8_gram20_leftRows.map Grid.ofRows
private theorem box27696_8_gram20_left_eq : splitChild? row27696Orientation.signs box27696_8_gram20_run0 0 0 7 11 (-78830143443693) false = box27696_8_gram20_left := by decide +kernel

private def box27696_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_8_gram20_run0 0 0 7 11 (-78830143443693) true).map Grid.toRows)
private def box27696_8_gram20_right : Option (Grid 12) := box27696_8_gram20_rightRows.map Grid.ofRows
private theorem box27696_8_gram20_right_eq : splitChild? row27696Orientation.signs box27696_8_gram20_run0 0 0 7 11 (-78830143443693) true = box27696_8_gram20_right := by decide +kernel

private def box27696_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram20_left.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a072716270628051403150212130a3b8a6b743a7a687a287528773869276327673856185608385639853b3a28051502185ba75ba52baa3b8a8b786b7a4b7a2b782b797b6b576b376b276))).map Grid.toRows)
private def box27696_8_gram21_run0 : Option (Grid 12) := box27696_8_gram21_run0Rows.map Grid.ofRows
private theorem box27696_8_gram21_run0_eq : (box27696_8_gram20_left.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a072716270628051403150212130a3b8a6b743a7a687a287528773869276327673856185608385639853b3a28051502185ba75ba52baa3b8a8b786b7a4b7a2b782b797b6b576b376b276)) = box27696_8_gram21_run0 := by decide +kernel

private def box27696_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram21_run0.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a0727162706280514031))).map Grid.toRows)
private def box27696_8_gram21_run32 : Option (Grid 12) := box27696_8_gram21_run32Rows.map Grid.ofRows
private theorem box27696_8_gram21_run32_eq : (box27696_8_gram21_run0.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a0727162706280514031)) = box27696_8_gram21_run32 := by decide +kernel

private def box27696_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram21_run32.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031))).map Grid.toRows)
private def box27696_8_gram21_run64 : Option (Grid 12) := box27696_8_gram21_run64Rows.map Grid.ofRows
private theorem box27696_8_gram21_run64_eq : (box27696_8_gram21_run32.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031)) = box27696_8_gram21_run64 := by decide +kernel

private def box27696_8_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram21_run64.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094))).map Grid.toRows)
private def box27696_8_gram21_run96 : Option (Grid 12) := box27696_8_gram21_run96Rows.map Grid.ofRows
private theorem box27696_8_gram21_run96_eq : (box27696_8_gram21_run64.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094)) = box27696_8_gram21_run96 := by decide +kernel

private def box27696_8_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram21_run96.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a0))).map Grid.toRows)
private def box27696_8_gram21_run128 : Option (Grid 12) := box27696_8_gram21_run128Rows.map Grid.ofRows
private theorem box27696_8_gram21_run128_eq : (box27696_8_gram21_run96.bind (run row27696Orientation.signs 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a0)) = box27696_8_gram21_run128 := by decide +kernel

private theorem box27696_8_gram21_run : box27696_8_gram20_left.bind (run row27696Orientation.signs 160 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a072716270628051403150212130a3b8a6b743a7a687a287528773869276327673856185608385639853b3a28051502185ba75ba52baa3b8a8b786b7a4b7a2b782b797b6b576b376b276) = box27696_8_gram21_run128 :=
  run_from_eq row27696Orientation.signs 32 128 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a072716270628051403150212130a3b8a6b743a7a687a287528773869276327673856185608385639853b3a28051502185ba75ba52baa3b8a8b786b7a4b7a2b782b797b6b576b376b276 box27696_8_gram21_run0_eq (run_from_eq row27696Orientation.signs 32 96 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a0727162706280514031 box27696_8_gram21_run32_eq (run_from_eq row27696Orientation.signs 32 64 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031 box27696_8_gram21_run64_eq (run_from_eq row27696Orientation.signs 32 32 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094 box27696_8_gram21_run96_eq (box27696_8_gram21_run128_eq))))

def box27696_8_gram21 : Tree 12 := .close 160 0x90766094907464726072706264816031403142b0b490974063b961a54395a1957094a1749174a193a9b2b0a2b092a092716270624391547190314031b32192a02130321032a9b097927691a561a5a395a0957194a1749174a1936083b073a9b2b0a2b1927162706243918091903197402130321032a9927691a561a5a3957094b184a174917492a381936083a9b27162706280919031403197402130321032a99876927691a561a5a3957094a174917492a36083a073a9b27162439180919031974021303210927691a561a5a174917492a38193a9b271627062403197402130321043a7327661a5a3957094a174917492a36083a9b2a072716270628051403150212130a3b8a6b743a7a687a287528773869276327673856185608385639853b3a28051502185ba75ba52baa3b8a8b786b7a4b7a2b782b797b6b576b376b276
private theorem box27696_8_gram21_checked : box27696_8_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27696_8_gram21_run (by decide +kernel)

private def box27696_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram20_right.bind (run row27696Orientation.signs 12 0x7063607270626031738661a57094a174a6b786b7a4b797b6))).map Grid.toRows)
private def box27696_8_gram22_run0 : Option (Grid 12) := box27696_8_gram22_run0Rows.map Grid.ofRows
private theorem box27696_8_gram22_run0_eq : (box27696_8_gram20_right.bind (run row27696Orientation.signs 12 0x7063607270626031738661a57094a174a6b786b7a4b797b6)) = box27696_8_gram22_run0 := by decide +kernel

private theorem box27696_8_gram22_run : box27696_8_gram20_right.bind (run row27696Orientation.signs 12 0x7063607270626031738661a57094a174a6b786b7a4b797b6) = box27696_8_gram22_run0 :=
  box27696_8_gram22_run0_eq

def box27696_8_gram22 : Tree 12 := .close 12 0x7063607270626031738661a57094a174a6b786b7a4b797b6
private theorem box27696_8_gram22_checked : box27696_8_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram22_run (by decide +kernel)

def box27696_8_gram20 : Tree 12 := .split 20 0x7162213032102130321021303210a4b22130a287327682b77386618585ba82ba86b742b7b276b176 7 11 (-78830143443693) box27696_8_gram21 box27696_8_gram22
private theorem box27696_8_gram20_checked : box27696_8_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram20_run box27696_8_gram20_left_eq box27696_8_gram20_right_eq box27696_8_gram21_checked box27696_8_gram22_checked

def box27696_8_gram16 : Tree 12 := .split 3 0xa395a3b8a8b7 6 7 (79815596467998) box27696_8_gram17 box27696_8_gram20
private theorem box27696_8_gram16_checked : box27696_8_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram16_run box27696_8_gram16_left_eq box27696_8_gram16_right_eq box27696_8_gram17_checked box27696_8_gram20_checked

def box27696_8_gram8 : Tree 12 := .split 2 0xb365b576 7 11 (-89932690760049) box27696_8_gram9 box27696_8_gram16
private theorem box27696_8_gram8_checked : box27696_8_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_8_gram8_run box27696_8_gram8_left_eq box27696_8_gram8_right_eq box27696_8_gram9_checked box27696_8_gram16_checked

def box27696_8_gram4 : Tree 12 := .split 2 0xa8b7b397 6 7 (60982866599303) box27696_8_gram5 box27696_8_gram8
private theorem box27696_8_gram4_checked : box27696_8_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram4_run box27696_8_gram4_left_eq box27696_8_gram4_right_eq box27696_8_gram5_checked box27696_8_gram8_checked

private def box27696_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_8_gram3_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box27696_8_gram23_run0 : Option (Grid 12) := box27696_8_gram23_run0Rows.map Grid.ofRows
private theorem box27696_8_gram23_run0_eq : (box27696_8_gram3_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7)) = box27696_8_gram23_run0 := by decide +kernel

private theorem box27696_8_gram23_run : box27696_8_gram3_right.bind (run row27696Orientation.signs 4 0xb7a8a8b7b7a8a8b7) = box27696_8_gram23_run0 :=
  box27696_8_gram23_run0_eq

def box27696_8_gram23 : Tree 12 := .close 4 0xb7a8a8b7b7a8a8b7
private theorem box27696_8_gram23_checked : box27696_8_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_8_gram23_run (by decide +kernel)

def box27696_8_gram3 : Tree 12 := .split 1 0x7386 7 11 (-67727596127337) box27696_8_gram4 box27696_8_gram23
theorem box27696_8_gram3_checked : box27696_8_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_8_gram3_run box27696_8_gram3_left_eq box27696_8_gram3_right_eq box27696_8_gram4_checked box27696_8_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
