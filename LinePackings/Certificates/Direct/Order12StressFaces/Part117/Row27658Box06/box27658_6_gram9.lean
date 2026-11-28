module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram8_left.bind (run row27658Orientation.signs 12 0x405140314350504150212130b08386725471437182713271))).map Grid.toRows)
private def box27658_6_gram9_run0 : Option (Grid 12) := box27658_6_gram9_run0Rows.map Grid.ofRows
private theorem box27658_6_gram9_run0_eq : (box27658_6_gram8_left.bind (run row27658Orientation.signs 12 0x405140314350504150212130b08386725471437182713271)) = box27658_6_gram9_run0 := by decide +kernel

private theorem box27658_6_gram9_run : box27658_6_gram8_left.bind (run row27658Orientation.signs 12 0x405140314350504150212130b08386725471437182713271) = box27658_6_gram9_run0 :=
  box27658_6_gram9_run0_eq

private def box27658_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram9_run0 0 0 0 7 (66178721184628) false).map Grid.toRows)
private def box27658_6_gram9_left : Option (Grid 12) := box27658_6_gram9_leftRows.map Grid.ofRows
private theorem box27658_6_gram9_left_eq : splitChild? row27658Orientation.signs box27658_6_gram9_run0 0 0 0 7 (66178721184628) false = box27658_6_gram9_left := by decide +kernel

private def box27658_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram9_run0 0 0 0 7 (66178721184628) true).map Grid.toRows)
private def box27658_6_gram9_right : Option (Grid 12) := box27658_6_gram9_rightRows.map Grid.ofRows
private theorem box27658_6_gram9_right_eq : splitChild? row27658Orientation.signs box27658_6_gram9_run0 0 0 0 7 (66178721184628) true = box27658_6_gram9_right := by decide +kernel

private def box27658_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram9_left.bind (run row27658Orientation.signs 13 0x5021974021309073a05240314370504140314370327097407310))).map Grid.toRows)
private def box27658_6_gram10_run0 : Option (Grid 12) := box27658_6_gram10_run0Rows.map Grid.ofRows
private theorem box27658_6_gram10_run0_eq : (box27658_6_gram9_left.bind (run row27658Orientation.signs 13 0x5021974021309073a05240314370504140314370327097407310)) = box27658_6_gram10_run0 := by decide +kernel

private theorem box27658_6_gram10_run : box27658_6_gram9_left.bind (run row27658Orientation.signs 13 0x5021974021309073a05240314370504140314370327097407310) = box27658_6_gram10_run0 :=
  box27658_6_gram10_run0_eq

private def box27658_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram10_run0 0 0 1 7 (-137052023203901) false).map Grid.toRows)
private def box27658_6_gram10_left : Option (Grid 12) := box27658_6_gram10_leftRows.map Grid.ofRows
private theorem box27658_6_gram10_left_eq : splitChild? row27658Orientation.signs box27658_6_gram10_run0 0 0 1 7 (-137052023203901) false = box27658_6_gram10_left := by decide +kernel

private def box27658_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram10_run0 0 0 1 7 (-137052023203901) true).map Grid.toRows)
private def box27658_6_gram10_right : Option (Grid 12) := box27658_6_gram10_rightRows.map Grid.ofRows
private theorem box27658_6_gram10_right_eq : splitChild? row27658Orientation.signs box27658_6_gram10_run0 0 0 1 7 (-137052023203901) true = box27658_6_gram10_right := by decide +kernel

private def box27658_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram10_left.bind (run row27658Orientation.signs 32 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a351405140315321b790437092709170a9509740b540954021306397a175b384b084957352739173617390738073507376325471437132718071507153414031437032707310))).map Grid.toRows)
private def box27658_6_gram11_run0 : Option (Grid 12) := box27658_6_gram11_run0Rows.map Grid.ofRows
private theorem box27658_6_gram11_run0_eq : (box27658_6_gram10_left.bind (run row27658Orientation.signs 32 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a351405140315321b790437092709170a9509740b540954021306397a175b384b084957352739173617390738073507376325471437132718071507153414031437032707310)) = box27658_6_gram11_run0 := by decide +kernel

private def box27658_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram11_run0.bind (run row27658Orientation.signs 32 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a35140514031))).map Grid.toRows)
private def box27658_6_gram11_run32 : Option (Grid 12) := box27658_6_gram11_run32Rows.map Grid.ofRows
private theorem box27658_6_gram11_run32_eq : (box27658_6_gram11_run0.bind (run row27658Orientation.signs 32 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a35140514031)) = box27658_6_gram11_run32 := by decide +kernel

private def box27658_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram11_run32.bind (run row27658Orientation.signs 5 0x21baa296a975a175b193))).map Grid.toRows)
private def box27658_6_gram11_run64 : Option (Grid 12) := box27658_6_gram11_run64Rows.map Grid.ofRows
private theorem box27658_6_gram11_run64_eq : (box27658_6_gram11_run32.bind (run row27658Orientation.signs 5 0x21baa296a975a175b193)) = box27658_6_gram11_run64 := by decide +kernel

private theorem box27658_6_gram11_run : box27658_6_gram10_left.bind (run row27658Orientation.signs 69 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a351405140315321b790437092709170a9509740b540954021306397a175b384b084957352739173617390738073507376325471437132718071507153414031437032707310) = box27658_6_gram11_run64 :=
  run_from_eq row27658Orientation.signs 32 37 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a351405140315321b790437092709170a9509740b540954021306397a175b384b084957352739173617390738073507376325471437132718071507153414031437032707310 box27658_6_gram11_run0_eq (run_from_eq row27658Orientation.signs 32 5 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a35140514031 box27658_6_gram11_run32_eq (box27658_6_gram11_run64_eq))

def box27658_6_gram11 : Tree 12 := .close 69 0x21baa296a975a175b1939173a763a753b352a3527632b281b2615341a32192709170974095404310a3b96397b287a296b6a5b175b384b193657352739073763265326132a351405140315321b790437092709170a9509740b540954021306397a175b384b084957352739173617390738073507376325471437132718071507153414031437032707310
private theorem box27658_6_gram11_checked : box27658_6_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram11_run (by decide +kernel)

private def box27658_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram10_right.bind (run row27658Orientation.signs 8 0x90734031431040314310405154714371))).map Grid.toRows)
private def box27658_6_gram12_run0 : Option (Grid 12) := box27658_6_gram12_run0Rows.map Grid.ofRows
private theorem box27658_6_gram12_run0_eq : (box27658_6_gram10_right.bind (run row27658Orientation.signs 8 0x90734031431040314310405154714371)) = box27658_6_gram12_run0 := by decide +kernel

private theorem box27658_6_gram12_run : box27658_6_gram10_right.bind (run row27658Orientation.signs 8 0x90734031431040314310405154714371) = box27658_6_gram12_run0 :=
  box27658_6_gram12_run0_eq

private def box27658_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram12_run0 0 0 0 7 (58492952334853) false).map Grid.toRows)
private def box27658_6_gram12_left : Option (Grid 12) := box27658_6_gram12_leftRows.map Grid.ofRows
private theorem box27658_6_gram12_left_eq : splitChild? row27658Orientation.signs box27658_6_gram12_run0 0 0 0 7 (58492952334853) false = box27658_6_gram12_left := by decide +kernel

private def box27658_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram12_run0 0 0 0 7 (58492952334853) true).map Grid.toRows)
private def box27658_6_gram12_right : Option (Grid 12) := box27658_6_gram12_rightRows.map Grid.ofRows
private theorem box27658_6_gram12_right_eq : splitChild? row27658Orientation.signs box27658_6_gram12_run0 0 0 0 7 (58492952334853) true = box27658_6_gram12_right := by decide +kernel

private def box27658_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram12_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952a152987092709840974095406497a296907376924031437092704270a950974095403210957390738073a0525271507140514031502143703270217097407310))).map Grid.toRows)
private def box27658_6_gram13_run0 : Option (Grid 12) := box27658_6_gram13_run0Rows.map Grid.ofRows
private theorem box27658_6_gram13_run0_eq : (box27658_6_gram12_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952a152987092709840974095406497a296907376924031437092704270a950974095403210957390738073a0525271507140514031502143703270217097407310)) = box27658_6_gram13_run0 := by decide +kernel

private def box27658_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram13_run0.bind (run row27658Orientation.signs 19 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952))).map Grid.toRows)
private def box27658_6_gram13_run32 : Option (Grid 12) := box27658_6_gram13_run32Rows.map Grid.ofRows
private theorem box27658_6_gram13_run32_eq : (box27658_6_gram13_run0.bind (run row27658Orientation.signs 19 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952)) = box27658_6_gram13_run32 := by decide +kernel

private theorem box27658_6_gram13_run : box27658_6_gram12_left.bind (run row27658Orientation.signs 51 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952a152987092709840974095406497a296907376924031437092704270a950974095403210957390738073a0525271507140514031502143703270217097407310) = box27658_6_gram13_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952a152987092709840974095406497a296907376924031437092704270a950974095403210957390738073a0525271507140514031502143703270217097407310 box27658_6_gram13_run0_eq (box27658_6_gram13_run32_eq)

def box27658_6_gram13 : Tree 12 := .close 51 0x21a8a296a175a8b4a763a952a452a3527632a4515341a821a8b9a3b96397a496a296b384a952a152987092709840974095406497a296907376924031437092704270a950974095403210957390738073a0525271507140514031502143703270217097407310
private theorem box27658_6_gram13_checked : box27658_6_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram13_run (by decide +kernel)

private def box27658_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram12_right.bind (run row27658Orientation.signs 32 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5b384b184b19365735273763261324051b790437092709170a9509740b540954021306397b0846173907380735073763280715071534140314370327097407310))).map Grid.toRows)
private def box27658_6_gram14_run0 : Option (Grid 12) := box27658_6_gram14_run0Rows.map Grid.ofRows
private theorem box27658_6_gram14_run0_eq : (box27658_6_gram12_right.bind (run row27658Orientation.signs 32 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5b384b184b19365735273763261324051b790437092709170a9509740b540954021306397b0846173907380735073763280715071534140314370327097407310)) = box27658_6_gram14_run0 := by decide +kernel

private def box27658_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram14_run0.bind (run row27658Orientation.signs 27 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5))).map Grid.toRows)
private def box27658_6_gram14_run32 : Option (Grid 12) := box27658_6_gram14_run32Rows.map Grid.ofRows
private theorem box27658_6_gram14_run32_eq : (box27658_6_gram14_run0.bind (run row27658Orientation.signs 27 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5)) = box27658_6_gram14_run32 := by decide +kernel

private theorem box27658_6_gram14_run : box27658_6_gram12_right.bind (run row27658Orientation.signs 59 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5b384b184b19365735273763261324051b790437092709170a9509740b540954021306397b0846173907380735073763280715071534140314370327097407310) = box27658_6_gram14_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5b384b184b19365735273763261324051b790437092709170a9509740b540954021306397b0846173907380735073763280715071534140314370327097407310 box27658_6_gram14_run0_eq (box27658_6_gram14_run32_eq)

def box27658_6_gram14 : Tree 12 := .close 59 0xb1a6b186b6a5a175617565a3b593b193b683957365739173a763b352a35276326132b261534186214370a3b9a3976397b287a296b6a5b384b184b19365735273763261324051b790437092709170a9509740b540954021306397b0846173907380735073763280715071534140314370327097407310
private theorem box27658_6_gram14_checked : box27658_6_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram14_run (by decide +kernel)

def box27658_6_gram12 : Tree 12 := .split 8 0x90734031431040314310405154714371 0 7 (58492952334853) box27658_6_gram13 box27658_6_gram14
private theorem box27658_6_gram12_checked : box27658_6_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram12_run box27658_6_gram12_left_eq box27658_6_gram12_right_eq box27658_6_gram13_checked box27658_6_gram14_checked

def box27658_6_gram10 : Tree 12 := .split 13 0x5021974021309073a05240314370504140314370327097407310 1 7 (-137052023203901) box27658_6_gram11 box27658_6_gram12
private theorem box27658_6_gram10_checked : box27658_6_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram10_run box27658_6_gram10_left_eq box27658_6_gram10_right_eq box27658_6_gram11_checked box27658_6_gram12_checked

private def box27658_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram9_right.bind (run row27658Orientation.signs 32 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b59395736573527376326532613254714371534170313270974095407130213073106397b38461739073763254714371507150417031403143703270974071307310))).map Grid.toRows)
private def box27658_6_gram15_run0 : Option (Grid 12) := box27658_6_gram15_run0Rows.map Grid.ofRows
private theorem box27658_6_gram15_run0_eq : (box27658_6_gram9_right.bind (run row27658Orientation.signs 32 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b59395736573527376326532613254714371534170313270974095407130213073106397b38461739073763254714371507150417031403143703270974071307310)) = box27658_6_gram15_run0 := by decide +kernel

private def box27658_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram15_run0.bind (run row27658Orientation.signs 15 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b593))).map Grid.toRows)
private def box27658_6_gram15_run32 : Option (Grid 12) := box27658_6_gram15_run32Rows.map Grid.ofRows
private theorem box27658_6_gram15_run32_eq : (box27658_6_gram15_run0.bind (run row27658Orientation.signs 15 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b593)) = box27658_6_gram15_run32 := by decide +kernel

private theorem box27658_6_gram15_run : box27658_6_gram9_right.bind (run row27658Orientation.signs 47 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b59395736573527376326532613254714371534170313270974095407130213073106397b38461739073763254714371507150417031403143703270974071307310) = box27658_6_gram15_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b59395736573527376326532613254714371534170313270974095407130213073106397b38461739073763254714371507150417031403143703270974071307310 box27658_6_gram15_run0_eq (box27658_6_gram15_run32_eq)

def box27658_6_gram15 : Tree 12 := .close 47 0xa763a753a3527632a261534132707310a3b96397a9b6b6a5a165b384b59395736573527376326532613254714371534170313270974095407130213073106397b38461739073763254714371507150417031403143703270974071307310
private theorem box27658_6_gram15_checked : box27658_6_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram15_run (by decide +kernel)

def box27658_6_gram9 : Tree 12 := .split 12 0x405140314350504150212130b08386725471437182713271 0 7 (66178721184628) box27658_6_gram10 box27658_6_gram15
theorem box27658_6_gram9_checked : box27658_6_gram9.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram9_run box27658_6_gram9_left_eq box27658_6_gram9_right_eq box27658_6_gram10_checked box27658_6_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
