module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram12_left.bind (run row27696Orientation.signs 4 0x75baa6877386b576))).map Grid.toRows)
private def box27696_12_gram13_run0 : Option (Grid 12) := box27696_12_gram13_run0Rows.map Grid.ofRows
private theorem box27696_12_gram13_run0_eq : (box27696_12_gram12_left.bind (run row27696Orientation.signs 4 0x75baa6877386b576)) = box27696_12_gram13_run0 := by decide +kernel

private theorem box27696_12_gram13_run : box27696_12_gram12_left.bind (run row27696Orientation.signs 4 0x75baa6877386b576) = box27696_12_gram13_run0 :=
  box27696_12_gram13_run0_eq

private def box27696_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram13_run0 0 0 7 11 (-89179219614370) false).map Grid.toRows)
private def box27696_12_gram13_left : Option (Grid 12) := box27696_12_gram13_leftRows.map Grid.ofRows
private theorem box27696_12_gram13_left_eq : splitChild? row27696Orientation.signs box27696_12_gram13_run0 0 0 7 11 (-89179219614370) false = box27696_12_gram13_left := by decide +kernel

private def box27696_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram13_run0 0 0 7 11 (-89179219614370) true).map Grid.toRows)
private def box27696_12_gram13_right : Option (Grid 12) := box27696_12_gram13_rightRows.map Grid.ofRows
private theorem box27696_12_gram13_right_eq : splitChild? row27696Orientation.signs box27696_12_gram13_run0 0 0 7 11 (-89179219614370) true = box27696_12_gram13_right := by decide +kernel

private def box27696_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram13_left.bind (run row27696Orientation.signs 3 0xa3b8a8b7b376))).map Grid.toRows)
private def box27696_12_gram14_run0 : Option (Grid 12) := box27696_12_gram14_run0Rows.map Grid.ofRows
private theorem box27696_12_gram14_run0_eq : (box27696_12_gram13_left.bind (run row27696Orientation.signs 3 0xa3b8a8b7b376)) = box27696_12_gram14_run0 := by decide +kernel

private theorem box27696_12_gram14_run : box27696_12_gram13_left.bind (run row27696Orientation.signs 3 0xa3b8a8b7b376) = box27696_12_gram14_run0 :=
  box27696_12_gram14_run0_eq

private def box27696_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram14_run0 0 0 6 7 (44875592475654) false).map Grid.toRows)
private def box27696_12_gram14_left : Option (Grid 12) := box27696_12_gram14_leftRows.map Grid.ofRows
private theorem box27696_12_gram14_left_eq : splitChild? row27696Orientation.signs box27696_12_gram14_run0 0 0 6 7 (44875592475654) false = box27696_12_gram14_left := by decide +kernel

private def box27696_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram14_run0 0 0 6 7 (44875592475654) true).map Grid.toRows)
private def box27696_12_gram14_right : Option (Grid 12) := box27696_12_gram14_rightRows.map Grid.ofRows
private theorem box27696_12_gram14_right_eq : splitChild? row27696Orientation.signs box27696_12_gram14_run0 0 0 6 7 (44875592475654) true = box27696_12_gram14_right := by decide +kernel

private def box27696_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram14_left.bind (run row27696Orientation.signs 32 0xa098a087a9b68073706270517186a0956185a0656083508380739853a653706285ba63b995b67386b576b37675a3608380739863756363b97386b376a365a6b786b7))).map Grid.toRows)
private def box27696_12_gram15_run0 : Option (Grid 12) := box27696_12_gram15_run0Rows.map Grid.ofRows
private theorem box27696_12_gram15_run0_eq : (box27696_12_gram14_left.bind (run row27696Orientation.signs 32 0xa098a087a9b68073706270517186a0956185a0656083508380739853a653706285ba63b995b67386b576b37675a3608380739863756363b97386b376a365a6b786b7)) = box27696_12_gram15_run0 := by decide +kernel

private def box27696_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram15_run0.bind (run row27696Orientation.signs 1 0xa098))).map Grid.toRows)
private def box27696_12_gram15_run32 : Option (Grid 12) := box27696_12_gram15_run32Rows.map Grid.ofRows
private theorem box27696_12_gram15_run32_eq : (box27696_12_gram15_run0.bind (run row27696Orientation.signs 1 0xa098)) = box27696_12_gram15_run32 := by decide +kernel

private theorem box27696_12_gram15_run : box27696_12_gram14_left.bind (run row27696Orientation.signs 33 0xa098a087a9b68073706270517186a0956185a0656083508380739853a653706285ba63b995b67386b576b37675a3608380739863756363b97386b376a365a6b786b7) = box27696_12_gram15_run32 :=
  run_from_eq row27696Orientation.signs 32 1 0xa098a087a9b68073706270517186a0956185a0656083508380739853a653706285ba63b995b67386b576b37675a3608380739863756363b97386b376a365a6b786b7 box27696_12_gram15_run0_eq (box27696_12_gram15_run32_eq)

private def box27696_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram15_run32 0 0 7 11 (-99428707533044) false).map Grid.toRows)
private def box27696_12_gram15_left : Option (Grid 12) := box27696_12_gram15_leftRows.map Grid.ofRows
private theorem box27696_12_gram15_left_eq : splitChild? row27696Orientation.signs box27696_12_gram15_run32 0 0 7 11 (-99428707533044) false = box27696_12_gram15_left := by decide +kernel

private def box27696_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram15_run32 0 0 7 11 (-99428707533044) true).map Grid.toRows)
private def box27696_12_gram15_right : Option (Grid 12) := box27696_12_gram15_rightRows.map Grid.ofRows
private theorem box27696_12_gram15_right_eq : splitChild? row27696Orientation.signs box27696_12_gram15_run32 0 0 7 11 (-99428707533044) true = box27696_12_gram15_right := by decide +kernel

private def box27696_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram15_left.bind (run row27696Orientation.signs 13 0x87a5a86575a38563756385baa3b873b8b3a8a8b7a6b786b7b5a7))).map Grid.toRows)
private def box27696_12_gram16_run0 : Option (Grid 12) := box27696_12_gram16_run0Rows.map Grid.ofRows
private theorem box27696_12_gram16_run0_eq : (box27696_12_gram15_left.bind (run row27696Orientation.signs 13 0x87a5a86575a38563756385baa3b873b8b3a8a8b7a6b786b7b5a7)) = box27696_12_gram16_run0 := by decide +kernel

private theorem box27696_12_gram16_run : box27696_12_gram15_left.bind (run row27696Orientation.signs 13 0x87a5a86575a38563756385baa3b873b8b3a8a8b7a6b786b7b5a7) = box27696_12_gram16_run0 :=
  box27696_12_gram16_run0_eq

def box27696_12_gram16 : Tree 12 := .close 13 0x87a5a86575a38563756385baa3b873b8b3a8a8b7a6b786b7b5a7
private theorem box27696_12_gram16_checked : box27696_12_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram16_run (by decide +kernel)

private def box27696_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram15_right.bind (run row27696Orientation.signs 24 0x957454937563548185ba75ba84a743a795b6b5a67386b576537675a3a653a3b873b8a8b7a6b786b7a4b797b6b376a490))).map Grid.toRows)
private def box27696_12_gram17_run0 : Option (Grid 12) := box27696_12_gram17_run0Rows.map Grid.ofRows
private theorem box27696_12_gram17_run0_eq : (box27696_12_gram15_right.bind (run row27696Orientation.signs 24 0x957454937563548185ba75ba84a743a795b6b5a67386b576537675a3a653a3b873b8a8b7a6b786b7a4b797b6b376a490)) = box27696_12_gram17_run0 := by decide +kernel

private theorem box27696_12_gram17_run : box27696_12_gram15_right.bind (run row27696Orientation.signs 24 0x957454937563548185ba75ba84a743a795b6b5a67386b576537675a3a653a3b873b8a8b7a6b786b7a4b797b6b376a490) = box27696_12_gram17_run0 :=
  box27696_12_gram17_run0_eq

def box27696_12_gram17 : Tree 12 := .close 24 0x957454937563548185ba75ba84a743a795b6b5a67386b576537675a3a653a3b873b8a8b7a6b786b7a4b797b6b376a490
private theorem box27696_12_gram17_checked : box27696_12_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram17_run (by decide +kernel)

def box27696_12_gram15 : Tree 12 := .split 33 0xa098a087a9b68073706270517186a0956185a0656083508380739853a653706285ba63b995b67386b576b37675a3608380739863756363b97386b376a365a6b786b7 7 11 (-99428707533044) box27696_12_gram16 box27696_12_gram17
private theorem box27696_12_gram15_checked : box27696_12_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram15_run box27696_12_gram15_left_eq box27696_12_gram15_right_eq box27696_12_gram16_checked box27696_12_gram17_checked

private def box27696_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram14_right.bind (run row27696Orientation.signs 10 0x82baa2b7b276b2969276a36575baa6b797b6b576))).map Grid.toRows)
private def box27696_12_gram18_run0 : Option (Grid 12) := box27696_12_gram18_run0Rows.map Grid.ofRows
private theorem box27696_12_gram18_run0_eq : (box27696_12_gram14_right.bind (run row27696Orientation.signs 10 0x82baa2b7b276b2969276a36575baa6b797b6b576)) = box27696_12_gram18_run0 := by decide +kernel

private theorem box27696_12_gram18_run : box27696_12_gram14_right.bind (run row27696Orientation.signs 10 0x82baa2b7b276b2969276a36575baa6b797b6b576) = box27696_12_gram18_run0 :=
  box27696_12_gram18_run0_eq

private def box27696_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram18_run0 0 0 7 11 (-99428707533044) false).map Grid.toRows)
private def box27696_12_gram18_left : Option (Grid 12) := box27696_12_gram18_leftRows.map Grid.ofRows
private theorem box27696_12_gram18_left_eq : splitChild? row27696Orientation.signs box27696_12_gram18_run0 0 0 7 11 (-99428707533044) false = box27696_12_gram18_left := by decide +kernel

private def box27696_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram18_run0 0 0 7 11 (-99428707533044) true).map Grid.toRows)
private def box27696_12_gram18_right : Option (Grid 12) := box27696_12_gram18_rightRows.map Grid.ofRows
private theorem box27696_12_gram18_right_eq : splitChild? row27696Orientation.signs box27696_12_gram18_run0 0 0 7 11 (-99428707533044) true = box27696_12_gram18_right := by decide +kernel

private def box27696_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram18_left.bind (run row27696Orientation.signs 32 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853a6538051503185ba75ba63b953a973b8b3a8b587a9b695b6a386b576a3655083807385637563a65385ba75ba63b9a3b873b8b3a8a8b7a6b786b7a4b797b6b576))).map Grid.toRows)
private def box27696_12_gram19_run0 : Option (Grid 12) := box27696_12_gram19_run0Rows.map Grid.ofRows
private theorem box27696_12_gram19_run0_eq : (box27696_12_gram18_left.bind (run row27696Orientation.signs 32 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853a6538051503185ba75ba63b953a973b8b3a8b587a9b695b6a386b576a3655083807385637563a65385ba75ba63b9a3b873b8b3a8a8b7a6b786b7a4b797b6b576)) = box27696_12_gram19_run0 := by decide +kernel

private def box27696_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram19_run0.bind (run row27696Orientation.signs 32 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853))).map Grid.toRows)
private def box27696_12_gram19_run32 : Option (Grid 12) := box27696_12_gram19_run32Rows.map Grid.ofRows
private theorem box27696_12_gram19_run32_eq : (box27696_12_gram19_run0.bind (run row27696Orientation.signs 32 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853)) = box27696_12_gram19_run32 := by decide +kernel

private def box27696_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram19_run32.bind (run row27696Orientation.signs 19 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b6))).map Grid.toRows)
private def box27696_12_gram19_run64 : Option (Grid 12) := box27696_12_gram19_run64Rows.map Grid.ofRows
private theorem box27696_12_gram19_run64_eq : (box27696_12_gram19_run32.bind (run row27696Orientation.signs 19 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b6)) = box27696_12_gram19_run64 := by decide +kernel

private theorem box27696_12_gram19_run : box27696_12_gram18_left.bind (run row27696Orientation.signs 83 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853a6538051503185ba75ba63b953a973b8b3a8b587a9b695b6a386b576a3655083807385637563a65385ba75ba63b9a3b873b8b3a8a8b7a6b786b7a4b797b6b576) = box27696_12_gram19_run64 :=
  run_from_eq row27696Orientation.signs 32 51 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853a6538051503185ba75ba63b953a973b8b3a8b587a9b695b6a386b576a3655083807385637563a65385ba75ba63b9a3b873b8b3a8a8b7a6b786b7a4b797b6b576 box27696_12_gram19_run0_eq (run_from_eq row27696Orientation.signs 32 19 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853 box27696_12_gram19_run32_eq (box27696_12_gram19_run64_eq))

def box27696_12_gram19 : Tree 12 := .close 83 0x716575947194619491747163975391536481548185ba75ba53a973b8649884a7a497b587a9b695b698a6b396a386b5769785618563758563756381639853a6538653a49085ba75baa098b58795b6b5a6a3865386b576638591856185a0656083856375639853a6538051503185ba75ba63b953a973b8b3a8b587a9b695b6a386b576a3655083807385637563a65385ba75ba63b9a3b873b8b3a8a8b7a6b786b7a4b797b6b576
private theorem box27696_12_gram19_checked : box27696_12_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram19_run (by decide +kernel)

private def box27696_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram18_right.bind (run row27696Orientation.signs 32 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6a1867186b576b376618575a385637563a4b285ba63b9b3a8a287a9b6b5a673865386a365a165a65385ba63b9a3b8a8b7a6b786b782b742b797b6b576b376b276))).map Grid.toRows)
private def box27696_12_gram20_run0 : Option (Grid 12) := box27696_12_gram20_run0Rows.map Grid.ofRows
private theorem box27696_12_gram20_run0_eq : (box27696_12_gram18_right.bind (run row27696Orientation.signs 32 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6a1867186b576b376618575a385637563a4b285ba63b9b3a8a287a9b6b5a673865386a365a165a65385ba63b9a3b8a8b7a6b786b782b742b797b6b576b376b276)) = box27696_12_gram20_run0 := by decide +kernel

private def box27696_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram20_run0.bind (run row27696Orientation.signs 32 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6))).map Grid.toRows)
private def box27696_12_gram20_run32 : Option (Grid 12) := box27696_12_gram20_run32Rows.map Grid.ofRows
private theorem box27696_12_gram20_run32_eq : (box27696_12_gram20_run0.bind (run row27696Orientation.signs 32 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6)) = box27696_12_gram20_run32 := by decide +kernel

private def box27696_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram20_run32.bind (run row27696Orientation.signs 9 0x7386538691a5a19391a5a19391a5a19385ba))).map Grid.toRows)
private def box27696_12_gram20_run64 : Option (Grid 12) := box27696_12_gram20_run64Rows.map Grid.ofRows
private theorem box27696_12_gram20_run64_eq : (box27696_12_gram20_run32.bind (run row27696Orientation.signs 9 0x7386538691a5a19391a5a19391a5a19385ba)) = box27696_12_gram20_run64 := by decide +kernel

private theorem box27696_12_gram20_run : box27696_12_gram18_right.bind (run row27696Orientation.signs 73 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6a1867186b576b376618575a385637563a4b285ba63b9b3a8a287a9b6b5a673865386a365a165a65385ba63b9a3b8a8b7a6b786b782b742b797b6b576b376b276) = box27696_12_gram20_run64 :=
  run_from_eq row27696Orientation.signs 32 41 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6a1867186b576b376618575a385637563a4b285ba63b9b3a8a287a9b6b5a673865386a365a165a65385ba63b9a3b8a8b7a6b786b782b742b797b6b576b376b276 box27696_12_gram20_run0_eq (run_from_eq row27696Orientation.signs 32 9 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6 box27696_12_gram20_run32_eq (box27696_12_gram20_run64_eq))

private def box27696_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram20_run64 0 0 6 7 (53472242662317) false).map Grid.toRows)
private def box27696_12_gram20_left : Option (Grid 12) := box27696_12_gram20_leftRows.map Grid.ofRows
private theorem box27696_12_gram20_left_eq : splitChild? row27696Orientation.signs box27696_12_gram20_run64 0 0 6 7 (53472242662317) false = box27696_12_gram20_left := by decide +kernel

private def box27696_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram20_run64 0 0 6 7 (53472242662317) true).map Grid.toRows)
private def box27696_12_gram20_right : Option (Grid 12) := box27696_12_gram20_rightRows.map Grid.ofRows
private theorem box27696_12_gram20_right_eq : splitChild? row27696Orientation.signs box27696_12_gram20_run64 0 0 6 7 (53472242662317) true = box27696_12_gram20_right := by decide +kernel

private def box27696_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram20_left.bind (run row27696Orientation.signs 20 0x719597657594957491747563548185ba75ba549797b695b673867186b576817661a57194a1937563))).map Grid.toRows)
private def box27696_12_gram21_run0 : Option (Grid 12) := box27696_12_gram21_run0Rows.map Grid.ofRows
private theorem box27696_12_gram21_run0_eq : (box27696_12_gram20_left.bind (run row27696Orientation.signs 20 0x719597657594957491747563548185ba75ba549797b695b673867186b576817661a57194a1937563)) = box27696_12_gram21_run0 := by decide +kernel

private theorem box27696_12_gram21_run : box27696_12_gram20_left.bind (run row27696Orientation.signs 20 0x719597657594957491747563548185ba75ba549797b695b673867186b576817661a57194a1937563) = box27696_12_gram21_run0 :=
  box27696_12_gram21_run0_eq

def box27696_12_gram21 : Tree 12 := .close 20 0x719597657594957491747563548185ba75ba549797b695b673867186b576817661a57194a1937563
private theorem box27696_12_gram21_checked : box27696_12_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram21_run (by decide +kernel)

private def box27696_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram20_right.bind (run row27696Orientation.signs 32 0x9761974161b991b6b19661a571949174b193a193a9b67186b17691766185a36571949174856385ba63b9a6b786b797b67186b576b37691a561a575a3a1937563))).map Grid.toRows)
private def box27696_12_gram22_run0 : Option (Grid 12) := box27696_12_gram22_run0Rows.map Grid.ofRows
private theorem box27696_12_gram22_run0_eq : (box27696_12_gram20_right.bind (run row27696Orientation.signs 32 0x9761974161b991b6b19661a571949174b193a193a9b67186b17691766185a36571949174856385ba63b9a6b786b797b67186b576b37691a561a575a3a1937563)) = box27696_12_gram22_run0 := by decide +kernel

private theorem box27696_12_gram22_run : box27696_12_gram20_right.bind (run row27696Orientation.signs 32 0x9761974161b991b6b19661a571949174b193a193a9b67186b17691766185a36571949174856385ba63b9a6b786b797b67186b576b37691a561a575a3a1937563) = box27696_12_gram22_run0 :=
  box27696_12_gram22_run0_eq

def box27696_12_gram22 : Tree 12 := .close 32 0x9761974161b991b6b19661a571949174b193a193a9b67186b17691766185a36571949174856385ba63b9a6b786b797b67186b576b37691a561a575a3a1937563
private theorem box27696_12_gram22_checked : box27696_12_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram22_run (by decide +kernel)

def box27696_12_gram20 : Tree 12 := .split 73 0x7386538691a5a19391a5a19391a5a19385ba63b995b6b576b37691a5a193756391a575a3a1937386538691a5a19385ba63b995b6b576b37691766185719475a3756384a77386538691a585ba63b9a4b795b6a1867186b576b376618575a385637563a4b285ba63b9b3a8a287a9b6b5a673865386a365a165a65385ba63b9a3b8a8b7a6b786b782b742b797b6b576b376b276 6 7 (53472242662317) box27696_12_gram21 box27696_12_gram22
private theorem box27696_12_gram20_checked : box27696_12_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram20_run box27696_12_gram20_left_eq box27696_12_gram20_right_eq box27696_12_gram21_checked box27696_12_gram22_checked

def box27696_12_gram18 : Tree 12 := .split 10 0x82baa2b7b276b2969276a36575baa6b797b6b576 7 11 (-99428707533044) box27696_12_gram19 box27696_12_gram20
private theorem box27696_12_gram18_checked : box27696_12_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram18_run box27696_12_gram18_left_eq box27696_12_gram18_right_eq box27696_12_gram19_checked box27696_12_gram20_checked

def box27696_12_gram14 : Tree 12 := .split 3 0xa3b8a8b7b376 6 7 (44875592475654) box27696_12_gram15 box27696_12_gram18
private theorem box27696_12_gram14_checked : box27696_12_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram14_run box27696_12_gram14_left_eq box27696_12_gram14_right_eq box27696_12_gram15_checked box27696_12_gram18_checked

private def box27696_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram13_right.bind (run row27696Orientation.signs 8 0x75a373b8b376a65363b9a3b8a8b7b376))).map Grid.toRows)
private def box27696_12_gram23_run0 : Option (Grid 12) := box27696_12_gram23_run0Rows.map Grid.ofRows
private theorem box27696_12_gram23_run0_eq : (box27696_12_gram13_right.bind (run row27696Orientation.signs 8 0x75a373b8b376a65363b9a3b8a8b7b376)) = box27696_12_gram23_run0 := by decide +kernel

private theorem box27696_12_gram23_run : box27696_12_gram13_right.bind (run row27696Orientation.signs 8 0x75a373b8b376a65363b9a3b8a8b7b376) = box27696_12_gram23_run0 :=
  box27696_12_gram23_run0_eq

private def box27696_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram23_run0 0 0 6 7 (44875592475654) false).map Grid.toRows)
private def box27696_12_gram23_left : Option (Grid 12) := box27696_12_gram23_leftRows.map Grid.ofRows
private theorem box27696_12_gram23_left_eq : splitChild? row27696Orientation.signs box27696_12_gram23_run0 0 0 6 7 (44875592475654) false = box27696_12_gram23_left := by decide +kernel

private def box27696_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram23_run0 0 0 6 7 (44875592475654) true).map Grid.toRows)
private def box27696_12_gram23_right : Option (Grid 12) := box27696_12_gram23_rightRows.map Grid.ofRows
private theorem box27696_12_gram23_right_eq : splitChild? row27696Orientation.signs box27696_12_gram23_run0 0 0 6 7 (44875592475654) true = box27696_12_gram23_right := by decide +kernel

private def box27696_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram23_left.bind (run row27696Orientation.signs 32 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563403185ba6397739632967186b576b376437692766185a365709475a3b5939763856385ba73b8a6b786b76497a397639797b695b67386b576b376b57397637563))).map Grid.toRows)
private def box27696_12_gram24_run0 : Option (Grid 12) := box27696_12_gram24_run0Rows.map Grid.ofRows
private theorem box27696_12_gram24_run0_eq : (box27696_12_gram23_left.bind (run row27696Orientation.signs 32 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563403185ba6397739632967186b576b376437692766185a365709475a3b5939763856385ba73b8a6b786b76497a397639797b695b67386b576b376b57397637563)) = box27696_12_gram24_run0 := by decide +kernel

private def box27696_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram24_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563))).map Grid.toRows)
private def box27696_12_gram24_run32 : Option (Grid 12) := box27696_12_gram24_run32Rows.map Grid.ofRows
private theorem box27696_12_gram24_run32_eq : (box27696_12_gram24_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563)) = box27696_12_gram24_run32 := by decide +kernel

private def box27696_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram24_run32.bind (run row27696Orientation.signs 24 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b176))).map Grid.toRows)
private def box27696_12_gram24_run64 : Option (Grid 12) := box27696_12_gram24_run64Rows.map Grid.ofRows
private theorem box27696_12_gram24_run64_eq : (box27696_12_gram24_run32.bind (run row27696Orientation.signs 24 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b176)) = box27696_12_gram24_run64 := by decide +kernel

private theorem box27696_12_gram24_run : box27696_12_gram23_left.bind (run row27696Orientation.signs 88 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563403185ba6397739632967186b576b376437692766185a365709475a3b5939763856385ba73b8a6b786b76497a397639797b695b67386b576b376b57397637563) = box27696_12_gram24_run64 :=
  run_from_eq row27696Orientation.signs 32 56 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563403185ba6397739632967186b576b376437692766185a365709475a3b5939763856385ba73b8a6b786b76497a397639797b695b67386b576b376b57397637563 box27696_12_gram24_run0_eq (run_from_eq row27696Orientation.signs 32 24 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563 box27696_12_gram24_run32_eq (box27696_12_gram24_run64_eq))

def box27696_12_gram24 : Tree 12 := .close 88 0xb17661a57194b193918398b191b0a1b8b1768176618571949174b193b08391639072b09191b085ba63b971b8b376b17681766185719470949174b593b193b08391739763856370b2b092907285ba63b995b67396b2967186b576b3766185917475a392a3b083b573a273807385637563403185ba6397739632967186b576b376437692766185a365709475a3b5939763856385ba73b8a6b786b76497a397639797b695b67386b576b376b57397637563
private theorem box27696_12_gram24_checked : box27696_12_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram24_run (by decide +kernel)

private def box27696_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram23_right.bind (run row27696Orientation.signs 17 0x738682ba63b9b296b37675a392a363b97386b3769276a36563b9a6b786b797b6b376))).map Grid.toRows)
private def box27696_12_gram25_run0 : Option (Grid 12) := box27696_12_gram25_run0Rows.map Grid.ofRows
private theorem box27696_12_gram25_run0_eq : (box27696_12_gram23_right.bind (run row27696Orientation.signs 17 0x738682ba63b9b296b37675a392a363b97386b3769276a36563b9a6b786b797b6b376)) = box27696_12_gram25_run0 := by decide +kernel

private theorem box27696_12_gram25_run : box27696_12_gram23_right.bind (run row27696Orientation.signs 17 0x738682ba63b9b296b37675a392a363b97386b3769276a36563b9a6b786b797b6b376) = box27696_12_gram25_run0 :=
  box27696_12_gram25_run0_eq

private def box27696_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram25_run0 0 0 7 11 (-78929731695697) false).map Grid.toRows)
private def box27696_12_gram25_left : Option (Grid 12) := box27696_12_gram25_leftRows.map Grid.ofRows
private theorem box27696_12_gram25_left_eq : splitChild? row27696Orientation.signs box27696_12_gram25_run0 0 0 7 11 (-78929731695697) false = box27696_12_gram25_left := by decide +kernel

private def box27696_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram25_run0 0 0 7 11 (-78929731695697) true).map Grid.toRows)
private def box27696_12_gram25_right : Option (Grid 12) := box27696_12_gram25_rightRows.map Grid.ofRows
private theorem box27696_12_gram25_right_eq : splitChild? row27696Orientation.signs box27696_12_gram25_run0 0 0 7 11 (-78929731695697) true = box27696_12_gram25_right := by decide +kernel

private def box27696_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram25_left.bind (run row27696Orientation.signs 11 0x85baa4b77386b576a365a4b8a3b8a8b7a6b786b784b7))).map Grid.toRows)
private def box27696_12_gram26_run0 : Option (Grid 12) := box27696_12_gram26_run0Rows.map Grid.ofRows
private theorem box27696_12_gram26_run0_eq : (box27696_12_gram25_left.bind (run row27696Orientation.signs 11 0x85baa4b77386b576a365a4b8a3b8a8b7a6b786b784b7)) = box27696_12_gram26_run0 := by decide +kernel

private theorem box27696_12_gram26_run : box27696_12_gram25_left.bind (run row27696Orientation.signs 11 0x85baa4b77386b576a365a4b8a3b8a8b7a6b786b784b7) = box27696_12_gram26_run0 :=
  box27696_12_gram26_run0_eq

private def box27696_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram26_run0 0 0 6 7 (53472242662317) false).map Grid.toRows)
private def box27696_12_gram26_left : Option (Grid 12) := box27696_12_gram26_leftRows.map Grid.ofRows
private theorem box27696_12_gram26_left_eq : splitChild? row27696Orientation.signs box27696_12_gram26_run0 0 0 6 7 (53472242662317) false = box27696_12_gram26_left := by decide +kernel

private def box27696_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram26_run0 0 0 6 7 (53472242662317) true).map Grid.toRows)
private def box27696_12_gram26_right : Option (Grid 12) := box27696_12_gram26_rightRows.map Grid.ofRows
private theorem box27696_12_gram26_right_eq : splitChild? row27696Orientation.signs box27696_12_gram26_run0 0 0 6 7 (53472242662317) true = box27696_12_gram26_right := by decide +kernel

private def box27696_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram26_left.bind (run row27696Orientation.signs 32 0x97657594957475635481534185ba95b654867386b57684764376817664856185719475a3b573917385637563548185ba86b784a76497639797b673867186b576b376618575a3b573))).map Grid.toRows)
private def box27696_12_gram27_run0 : Option (Grid 12) := box27696_12_gram27_run0Rows.map Grid.ofRows
private theorem box27696_12_gram27_run0_eq : (box27696_12_gram26_left.bind (run row27696Orientation.signs 32 0x97657594957475635481534185ba95b654867386b57684764376817664856185719475a3b573917385637563548185ba86b784a76497639797b673867186b576b376618575a3b573)) = box27696_12_gram27_run0 := by decide +kernel

private def box27696_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram27_run0.bind (run row27696Orientation.signs 4 0x9765759495747563))).map Grid.toRows)
private def box27696_12_gram27_run32 : Option (Grid 12) := box27696_12_gram27_run32Rows.map Grid.ofRows
private theorem box27696_12_gram27_run32_eq : (box27696_12_gram27_run0.bind (run row27696Orientation.signs 4 0x9765759495747563)) = box27696_12_gram27_run32 := by decide +kernel

private theorem box27696_12_gram27_run : box27696_12_gram26_left.bind (run row27696Orientation.signs 36 0x97657594957475635481534185ba95b654867386b57684764376817664856185719475a3b573917385637563548185ba86b784a76497639797b673867186b576b376618575a3b573) = box27696_12_gram27_run32 :=
  run_from_eq row27696Orientation.signs 32 4 0x97657594957475635481534185ba95b654867386b57684764376817664856185719475a3b573917385637563548185ba86b784a76497639797b673867186b576b376618575a3b573 box27696_12_gram27_run0_eq (box27696_12_gram27_run32_eq)

def box27696_12_gram27 : Tree 12 := .close 36 0x97657594957475635481534185ba95b654867386b57684764376817664856185719475a3b573917385637563548185ba86b784a76497639797b673867186b576b376618575a3b573
private theorem box27696_12_gram27_checked : box27696_12_gram27.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram27_run (by decide +kernel)

private def box27696_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram26_right.bind (run row27696Orientation.signs 32 0x71967186917661a5917461b9a1b87186b1768176618571949174b19385ba7186b57691766185719491748563756385bab5a673867186917661857194917385ba63b9a6b786b797b67186b576b376618575a37563))).map Grid.toRows)
private def box27696_12_gram28_run0 : Option (Grid 12) := box27696_12_gram28_run0Rows.map Grid.ofRows
private theorem box27696_12_gram28_run0_eq : (box27696_12_gram26_right.bind (run row27696Orientation.signs 32 0x71967186917661a5917461b9a1b87186b1768176618571949174b19385ba7186b57691766185719491748563756385bab5a673867186917661857194917385ba63b9a6b786b797b67186b576b376618575a37563)) = box27696_12_gram28_run0 := by decide +kernel

private def box27696_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram28_run0.bind (run row27696Orientation.signs 10 0x71967186917661a5917461b9a1b87186b1768176))).map Grid.toRows)
private def box27696_12_gram28_run32 : Option (Grid 12) := box27696_12_gram28_run32Rows.map Grid.ofRows
private theorem box27696_12_gram28_run32_eq : (box27696_12_gram28_run0.bind (run row27696Orientation.signs 10 0x71967186917661a5917461b9a1b87186b1768176)) = box27696_12_gram28_run32 := by decide +kernel

private theorem box27696_12_gram28_run : box27696_12_gram26_right.bind (run row27696Orientation.signs 42 0x71967186917661a5917461b9a1b87186b1768176618571949174b19385ba7186b57691766185719491748563756385bab5a673867186917661857194917385ba63b9a6b786b797b67186b576b376618575a37563) = box27696_12_gram28_run32 :=
  run_from_eq row27696Orientation.signs 32 10 0x71967186917661a5917461b9a1b87186b1768176618571949174b19385ba7186b57691766185719491748563756385bab5a673867186917661857194917385ba63b9a6b786b797b67186b576b376618575a37563 box27696_12_gram28_run0_eq (box27696_12_gram28_run32_eq)

def box27696_12_gram28 : Tree 12 := .close 42 0x71967186917661a5917461b9a1b87186b1768176618571949174b19385ba7186b57691766185719491748563756385bab5a673867186917661857194917385ba63b9a6b786b797b67186b576b376618575a37563
private theorem box27696_12_gram28_checked : box27696_12_gram28.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram28_run (by decide +kernel)

def box27696_12_gram26 : Tree 12 := .split 11 0x85baa4b77386b576a365a4b8a3b8a8b7a6b786b784b7 6 7 (53472242662317) box27696_12_gram27 box27696_12_gram28
private theorem box27696_12_gram26_checked : box27696_12_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram26_run box27696_12_gram26_left_eq box27696_12_gram26_right_eq box27696_12_gram27_checked box27696_12_gram28_checked

private def box27696_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram25_right.bind (run row27696Orientation.signs 32 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba75ba63b9a28773867186b576b376437692766185a365709475a3b573856385ba75ba63b9a3b873b8a8b7a6b786b764b782b7649797b6b576b37675a3b5737563))).map Grid.toRows)
private def box27696_12_gram29_run0 : Option (Grid 12) := box27696_12_gram29_run0Rows.map Grid.ofRows
private theorem box27696_12_gram29_run0_eq : (box27696_12_gram25_right.bind (run row27696Orientation.signs 32 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba75ba63b9a28773867186b576b376437692766185a365709475a3b573856385ba75ba63b9a3b873b8a8b7a6b786b764b782b7649797b6b576b37675a3b5737563)) = box27696_12_gram29_run0 := by decide +kernel

private def box27696_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram29_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba))).map Grid.toRows)
private def box27696_12_gram29_run32 : Option (Grid 12) := box27696_12_gram29_run32Rows.map Grid.ofRows
private theorem box27696_12_gram29_run32_eq : (box27696_12_gram29_run0.bind (run row27696Orientation.signs 32 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba)) = box27696_12_gram29_run32 := by decide +kernel

private def box27696_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram29_run32.bind (run row27696Orientation.signs 15 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9))).map Grid.toRows)
private def box27696_12_gram29_run64 : Option (Grid 12) := box27696_12_gram29_run64Rows.map Grid.ofRows
private theorem box27696_12_gram29_run64_eq : (box27696_12_gram29_run32.bind (run row27696Orientation.signs 15 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9)) = box27696_12_gram29_run64 := by decide +kernel

private theorem box27696_12_gram29_run : box27696_12_gram25_right.bind (run row27696Orientation.signs 79 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba75ba63b9a28773867186b576b376437692766185a365709475a3b573856385ba75ba63b9a3b873b8a8b7a6b786b764b782b7649797b6b576b37675a3b5737563) = box27696_12_gram29_run64 :=
  run_from_eq row27696Orientation.signs 32 47 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba75ba63b9a28773867186b576b376437692766185a365709475a3b573856385ba75ba63b9a3b873b8a8b7a6b786b764b782b7649797b6b576b37675a3b5737563 box27696_12_gram29_run0_eq (run_from_eq row27696Orientation.signs 32 15 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba box27696_12_gram29_run32_eq (box27696_12_gram29_run64_eq))

def box27696_12_gram29 : Tree 12 := .close 79 0xb17661a57194b193a1b891b6b176817661a571949174b193916391b063b9a1b871b861b7b376b1768176618571949174b193b08391738563b07285ba63b9b29673867186b576b37661857094917475a392a3b083b57385638072403185ba75ba63b9a28773867186b576b376437692766185a365709475a3b573856385ba75ba63b9a3b873b8a8b7a6b786b764b782b7649797b6b576b37675a3b5737563
private theorem box27696_12_gram29_checked : box27696_12_gram29.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram29_run (by decide +kernel)

def box27696_12_gram25 : Tree 12 := .split 17 0x738682ba63b9b296b37675a392a363b97386b3769276a36563b9a6b786b797b6b376 7 11 (-78929731695697) box27696_12_gram26 box27696_12_gram29
private theorem box27696_12_gram25_checked : box27696_12_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram25_run box27696_12_gram25_left_eq box27696_12_gram25_right_eq box27696_12_gram26_checked box27696_12_gram29_checked

def box27696_12_gram23 : Tree 12 := .split 8 0x75a373b8b376a65363b9a3b8a8b7b376 6 7 (44875592475654) box27696_12_gram24 box27696_12_gram25
private theorem box27696_12_gram23_checked : box27696_12_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram23_run box27696_12_gram23_left_eq box27696_12_gram23_right_eq box27696_12_gram24_checked box27696_12_gram25_checked

def box27696_12_gram13 : Tree 12 := .split 4 0x75baa6877386b576 7 11 (-89179219614370) box27696_12_gram14 box27696_12_gram23
theorem box27696_12_gram13_checked : box27696_12_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram13_run box27696_12_gram13_left_eq box27696_12_gram13_right_eq box27696_12_gram14_checked box27696_12_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
