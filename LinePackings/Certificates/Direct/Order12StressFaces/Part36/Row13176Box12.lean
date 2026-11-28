module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13176_12_start : Option (Grid 12) := box13176_12_startRows.map Grid.ofRows
private theorem box13176_12_start_eq : (some (angleStart row13176Pattern row13176Cuts (209329421742506, 209698857649439))) = box13176_12_start := by decide +kernel

private def box13176_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_start.bind (run row13176Orientation.signs 23 0xb05461baa154705442514051213084b5b17451745074327064b954b754a7b1a751a7a9b6a8b597b451a4a1746372))).map Grid.toRows)
private def box13176_12_gram0_run0 : Option (Grid 12) := box13176_12_gram0_run0Rows.map Grid.ofRows
private theorem box13176_12_gram0_run0_eq : (box13176_12_start.bind (run row13176Orientation.signs 23 0xb05461baa154705442514051213084b5b17451745074327064b954b754a7b1a751a7a9b6a8b597b451a4a1746372)) = box13176_12_gram0_run0 := by decide +kernel

private theorem box13176_12_gram0_run : box13176_12_start.bind (run row13176Orientation.signs 23 0xb05461baa154705442514051213084b5b17451745074327064b954b754a7b1a751a7a9b6a8b597b451a4a1746372) = box13176_12_gram0_run0 :=
  box13176_12_gram0_run0_eq

private def box13176_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram0_run0 0 0 3 9 (149415746404548) false).map Grid.toRows)
private def box13176_12_gram0_left : Option (Grid 12) := box13176_12_gram0_leftRows.map Grid.ofRows
private theorem box13176_12_gram0_left_eq : splitChild? row13176Orientation.signs box13176_12_gram0_run0 0 0 3 9 (149415746404548) false = box13176_12_gram0_left := by decide +kernel

private def box13176_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram0_run0 0 0 3 9 (149415746404548) true).map Grid.toRows)
private def box13176_12_gram0_right : Option (Grid 12) := box13176_12_gram0_rightRows.map Grid.ofRows
private theorem box13176_12_gram0_right_eq : splitChild? row13176Orientation.signs box13176_12_gram0_run0 0 0 3 9 (149415746404548) true = box13176_12_gram0_right := by decide +kernel

private def box13176_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8))).map Grid.toRows)
private def box13176_12_gram1_run0 : Option (Grid 12) := box13176_12_gram1_run0Rows.map Grid.ofRows
private theorem box13176_12_gram1_run0_eq : (box13176_12_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8)) = box13176_12_gram1_run0 := by decide +kernel

private theorem box13176_12_gram1_run : box13176_12_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8) = box13176_12_gram1_run0 :=
  box13176_12_gram1_run0_eq

private def box13176_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram1_run0 0 0 1 6 (20544298743475) false).map Grid.toRows)
private def box13176_12_gram1_left : Option (Grid 12) := box13176_12_gram1_leftRows.map Grid.ofRows
private theorem box13176_12_gram1_left_eq : splitChild? row13176Orientation.signs box13176_12_gram1_run0 0 0 1 6 (20544298743475) false = box13176_12_gram1_left := by decide +kernel

private def box13176_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram1_run0 0 0 1 6 (20544298743475) true).map Grid.toRows)
private def box13176_12_gram1_right : Option (Grid 12) := box13176_12_gram1_rightRows.map Grid.ofRows
private theorem box13176_12_gram1_right_eq : splitChild? row13176Orientation.signs box13176_12_gram1_run0 0 0 1 6 (20544298743475) true = box13176_12_gram1_right := by decide +kernel

private def box13176_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram1_left.bind (run row13176Orientation.signs 32 0x312032b821a882a6a286b8a5b2a5826586a165a1a861a2512130321061a881a521a551747183a861a28681a5a28582655174718386a165a181a681a5a875617464a787b676a17651))).map Grid.toRows)
private def box13176_12_gram2_run0 : Option (Grid 12) := box13176_12_gram2_run0Rows.map Grid.ofRows
private theorem box13176_12_gram2_run0_eq : (box13176_12_gram1_left.bind (run row13176Orientation.signs 32 0x312032b821a882a6a286b8a5b2a5826586a165a1a861a2512130321061a881a521a551747183a861a28681a5a28582655174718386a165a181a681a5a875617464a787b676a17651)) = box13176_12_gram2_run0 := by decide +kernel

private def box13176_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram2_run0.bind (run row13176Orientation.signs 4 0x312032b821a882a6))).map Grid.toRows)
private def box13176_12_gram2_run32 : Option (Grid 12) := box13176_12_gram2_run32Rows.map Grid.ofRows
private theorem box13176_12_gram2_run32_eq : (box13176_12_gram2_run0.bind (run row13176Orientation.signs 4 0x312032b821a882a6)) = box13176_12_gram2_run32 := by decide +kernel

private theorem box13176_12_gram2_run : box13176_12_gram1_left.bind (run row13176Orientation.signs 36 0x312032b821a882a6a286b8a5b2a5826586a165a1a861a2512130321061a881a521a551747183a861a28681a5a28582655174718386a165a181a681a5a875617464a787b676a17651) = box13176_12_gram2_run32 :=
  run_from_eq row13176Orientation.signs 32 4 0x312032b821a882a6a286b8a5b2a5826586a165a1a861a2512130321061a881a521a551747183a861a28681a5a28582655174718386a165a181a681a5a875617464a787b676a17651 box13176_12_gram2_run0_eq (box13176_12_gram2_run32_eq)

def box13176_12_gram2 : Tree 12 := .close 36 0x312032b821a882a6a286b8a5b2a5826586a165a1a861a2512130321061a881a521a551747183a861a28681a5a28582655174718386a165a181a681a5a875617464a787b676a17651
private theorem box13176_12_gram2_checked : box13176_12_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box13176_12_gram2_run (by decide +kernel)

private def box13176_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram1_right.bind (run row13176Orientation.signs 3 0x64a197b676a1))).map Grid.toRows)
private def box13176_12_gram3_run0 : Option (Grid 12) := box13176_12_gram3_run0Rows.map Grid.ofRows
private theorem box13176_12_gram3_run0_eq : (box13176_12_gram1_right.bind (run row13176Orientation.signs 3 0x64a197b676a1)) = box13176_12_gram3_run0 := by decide +kernel

private theorem box13176_12_gram3_run : box13176_12_gram1_right.bind (run row13176Orientation.signs 3 0x64a197b676a1) = box13176_12_gram3_run0 :=
  box13176_12_gram3_run0_eq

private def box13176_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram3_run0 0 0 0 9 (-46410616235807) false).map Grid.toRows)
private def box13176_12_gram3_left : Option (Grid 12) := box13176_12_gram3_leftRows.map Grid.ofRows
private theorem box13176_12_gram3_left_eq : splitChild? row13176Orientation.signs box13176_12_gram3_run0 0 0 0 9 (-46410616235807) false = box13176_12_gram3_left := by decide +kernel

private def box13176_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram3_run0 0 0 0 9 (-46410616235807) true).map Grid.toRows)
private def box13176_12_gram3_right : Option (Grid 12) := box13176_12_gram3_rightRows.map Grid.ofRows
private theorem box13176_12_gram3_right_eq : splitChild? row13176Orientation.signs box13176_12_gram3_run0 0 0 0 9 (-46410616235807) true = box13176_12_gram3_right := by decide +kernel

private def box13176_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram3_left.bind (run row13176Orientation.signs 1 0xb093))).map Grid.toRows)
private def box13176_12_gram4_run0 : Option (Grid 12) := box13176_12_gram4_run0Rows.map Grid.ofRows
private theorem box13176_12_gram4_run0_eq : (box13176_12_gram3_left.bind (run row13176Orientation.signs 1 0xb093)) = box13176_12_gram4_run0 := by decide +kernel

private theorem box13176_12_gram4_run : box13176_12_gram3_left.bind (run row13176Orientation.signs 1 0xb093) = box13176_12_gram4_run0 :=
  box13176_12_gram4_run0_eq

private def box13176_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram4_run0 0 0 2 4 (-31069744065215) false).map Grid.toRows)
private def box13176_12_gram4_left : Option (Grid 12) := box13176_12_gram4_leftRows.map Grid.ofRows
private theorem box13176_12_gram4_left_eq : splitChild? row13176Orientation.signs box13176_12_gram4_run0 0 0 2 4 (-31069744065215) false = box13176_12_gram4_left := by decide +kernel

private def box13176_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram4_run0 0 0 2 4 (-31069744065215) true).map Grid.toRows)
private def box13176_12_gram4_right : Option (Grid 12) := box13176_12_gram4_rightRows.map Grid.ofRows
private theorem box13176_12_gram4_right_eq : splitChild? row13176Orientation.signs box13176_12_gram4_run0 0 0 2 4 (-31069744065215) true = box13176_12_gram4_right := by decide +kernel

private def box13176_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram4_left.bind (run row13176Orientation.signs 12 0x72a6a25442a6a276a25476a264a1612042a62174a254a251))).map Grid.toRows)
private def box13176_12_gram5_run0 : Option (Grid 12) := box13176_12_gram5_run0Rows.map Grid.ofRows
private theorem box13176_12_gram5_run0_eq : (box13176_12_gram4_left.bind (run row13176Orientation.signs 12 0x72a6a25442a6a276a25476a264a1612042a62174a254a251)) = box13176_12_gram5_run0 := by decide +kernel

private theorem box13176_12_gram5_run : box13176_12_gram4_left.bind (run row13176Orientation.signs 12 0x72a6a25442a6a276a25476a264a1612042a62174a254a251) = box13176_12_gram5_run0 :=
  box13176_12_gram5_run0_eq

def box13176_12_gram5 : Tree 12 := .close 12 0x72a6a25442a6a276a25476a264a1612042a62174a254a251
private theorem box13176_12_gram5_checked : box13176_12_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box13176_12_gram5_run (by decide +kernel)

private def box13176_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram4_right.bind (run row13176Orientation.signs 10 0xa162615265a1a261a25121306120321060b82154))).map Grid.toRows)
private def box13176_12_gram6_run0 : Option (Grid 12) := box13176_12_gram6_run0Rows.map Grid.ofRows
private theorem box13176_12_gram6_run0_eq : (box13176_12_gram4_right.bind (run row13176Orientation.signs 10 0xa162615265a1a261a25121306120321060b82154)) = box13176_12_gram6_run0 := by decide +kernel

private theorem box13176_12_gram6_run : box13176_12_gram4_right.bind (run row13176Orientation.signs 10 0xa162615265a1a261a25121306120321060b82154) = box13176_12_gram6_run0 :=
  box13176_12_gram6_run0_eq

def box13176_12_gram6 : Tree 12 := .close 10 0xa162615265a1a261a25121306120321060b82154
private theorem box13176_12_gram6_checked : box13176_12_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box13176_12_gram6_run (by decide +kernel)

def box13176_12_gram4 : Tree 12 := .split 1 0xb093 2 4 (-31069744065215) box13176_12_gram5 box13176_12_gram6
private theorem box13176_12_gram4_checked : box13176_12_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box13176_12_gram4_run box13176_12_gram4_left_eq box13176_12_gram4_right_eq box13176_12_gram5_checked box13176_12_gram6_checked

private def box13176_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram3_right.bind (run row13176Orientation.signs 7 0x84758740849090b8b07440717093))).map Grid.toRows)
private def box13176_12_gram7_run0 : Option (Grid 12) := box13176_12_gram7_run0Rows.map Grid.ofRows
private theorem box13176_12_gram7_run0_eq : (box13176_12_gram3_right.bind (run row13176Orientation.signs 7 0x84758740849090b8b07440717093)) = box13176_12_gram7_run0 := by decide +kernel

private theorem box13176_12_gram7_run : box13176_12_gram3_right.bind (run row13176Orientation.signs 7 0x84758740849090b8b07440717093) = box13176_12_gram7_run0 :=
  box13176_12_gram7_run0_eq

private def box13176_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram7_run0 0 0 7 8 (129374373648820) false).map Grid.toRows)
private def box13176_12_gram7_left : Option (Grid 12) := box13176_12_gram7_leftRows.map Grid.ofRows
private theorem box13176_12_gram7_left_eq : splitChild? row13176Orientation.signs box13176_12_gram7_run0 0 0 7 8 (129374373648820) false = box13176_12_gram7_left := by decide +kernel

private def box13176_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_12_gram7_run0 0 0 7 8 (129374373648820) true).map Grid.toRows)
private def box13176_12_gram7_right : Option (Grid 12) := box13176_12_gram7_rightRows.map Grid.ofRows
private theorem box13176_12_gram7_right_eq : splitChild? row13176Orientation.signs box13176_12_gram7_run0 0 0 7 8 (129374373648820) true = box13176_12_gram7_right := by decide +kernel

private def box13176_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram7_left.bind (run row13176Orientation.signs 2 0x80748754))).map Grid.toRows)
private def box13176_12_gram8_run0 : Option (Grid 12) := box13176_12_gram8_run0Rows.map Grid.ofRows
private theorem box13176_12_gram8_run0_eq : (box13176_12_gram7_left.bind (run row13176Orientation.signs 2 0x80748754)) = box13176_12_gram8_run0 := by decide +kernel

private theorem box13176_12_gram8_run : box13176_12_gram7_left.bind (run row13176Orientation.signs 2 0x80748754) = box13176_12_gram8_run0 :=
  box13176_12_gram8_run0_eq

def box13176_12_gram8 : Tree 12 := .close 2 0x80748754
private theorem box13176_12_gram8_checked : box13176_12_gram8.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box13176_12_gram8_run (by decide +kernel)

private def box13176_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram7_right.bind (run row13176Orientation.signs 32 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a1547183704340718490431081a5a98595a481945174a854718370434071849032709130a9b881a5a98595a481949084a85470439130431093b84098a985b875a875847595a48754a9619130))).map Grid.toRows)
private def box13176_12_gram9_run0 : Option (Grid 12) := box13176_12_gram9_run0Rows.map Grid.ofRows
private theorem box13176_12_gram9_run0_eq : (box13176_12_gram7_right.bind (run row13176Orientation.signs 32 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a1547183704340718490431081a5a98595a481945174a854718370434071849032709130a9b881a5a98595a481949084a85470439130431093b84098a985b875a875847595a48754a9619130)) = box13176_12_gram9_run0 := by decide +kernel

private def box13176_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram9_run0.bind (run row13176Orientation.signs 32 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a15471837043407184904310))).map Grid.toRows)
private def box13176_12_gram9_run32 : Option (Grid 12) := box13176_12_gram9_run32Rows.map Grid.ofRows
private theorem box13176_12_gram9_run32_eq : (box13176_12_gram9_run0.bind (run row13176Orientation.signs 32 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a15471837043407184904310)) = box13176_12_gram9_run32 := by decide +kernel

private def box13176_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram9_run32.bind (run row13176Orientation.signs 12 0x50424071704150414098429792a642a6a296a98597859285))).map Grid.toRows)
private def box13176_12_gram9_run64 : Option (Grid 12) := box13176_12_gram9_run64Rows.map Grid.ofRows
private theorem box13176_12_gram9_run64_eq : (box13176_12_gram9_run32.bind (run row13176Orientation.signs 12 0x50424071704150414098429792a642a6a296a98597859285)) = box13176_12_gram9_run64 := by decide +kernel

private theorem box13176_12_gram9_run : box13176_12_gram7_right.bind (run row13176Orientation.signs 76 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a1547183704340718490431081a5a98595a481945174a854718370434071849032709130a9b881a5a98595a481949084a85470439130431093b84098a985b875a875847595a48754a9619130) = box13176_12_gram9_run64 :=
  run_from_eq row13176Orientation.signs 32 44 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a1547183704340718490431081a5a98595a481945174a854718370434071849032709130a9b881a5a98595a481949084a85470439130431093b84098a985b875a875847595a48754a9619130 box13176_12_gram9_run0_eq (run_from_eq row13176Orientation.signs 32 12 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a15471837043407184904310 box13176_12_gram9_run32_eq (box13176_12_gram9_run64_eq))

def box13176_12_gram9 : Tree 12 := .close 76 0x50424071704150414098429792a642a6a296a9859785928595a48094a9745174a8548254718364a14071a25142519741704184909130213061b993b881a59785b87595a49084b17451748754a1547183704340718490431081a5a98595a481945174a854718370434071849032709130a9b881a5a98595a481949084a85470439130431093b84098a985b875a875847595a48754a9619130
private theorem box13176_12_gram9_checked : box13176_12_gram9.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box13176_12_gram9_run (by decide +kernel)

def box13176_12_gram7 : Tree 12 := .split 7 0x84758740849090b8b07440717093 7 8 (129374373648820) box13176_12_gram8 box13176_12_gram9
private theorem box13176_12_gram7_checked : box13176_12_gram7.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13176_12_gram7_run box13176_12_gram7_left_eq box13176_12_gram7_right_eq box13176_12_gram8_checked box13176_12_gram9_checked

def box13176_12_gram3 : Tree 12 := .split 3 0x64a197b676a1 0 9 (-46410616235807) box13176_12_gram4 box13176_12_gram7
private theorem box13176_12_gram3_checked : box13176_12_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box13176_12_gram3_run box13176_12_gram3_left_eq box13176_12_gram3_right_eq box13176_12_gram4_checked box13176_12_gram7_checked

def box13176_12_gram1 : Tree 12 := .split 5 0x86b986b3908363b993b8 1 6 (20544298743475) box13176_12_gram2 box13176_12_gram3
private theorem box13176_12_gram1_checked : box13176_12_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13176_12_gram1_run box13176_12_gram1_left_eq box13176_12_gram1_right_eq box13176_12_gram2_checked box13176_12_gram3_checked

private def box13176_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_12_gram0_right.bind (run row13176Orientation.signs 4 0x30a993b8a9b4b983))).map Grid.toRows)
private def box13176_12_gram10_run0 : Option (Grid 12) := box13176_12_gram10_run0Rows.map Grid.ofRows
private theorem box13176_12_gram10_run0_eq : (box13176_12_gram0_right.bind (run row13176Orientation.signs 4 0x30a993b8a9b4b983)) = box13176_12_gram10_run0 := by decide +kernel

private theorem box13176_12_gram10_run : box13176_12_gram0_right.bind (run row13176Orientation.signs 4 0x30a993b8a9b4b983) = box13176_12_gram10_run0 :=
  box13176_12_gram10_run0_eq

def box13176_12_gram10 : Tree 12 := .close 4 0x30a993b8a9b4b983
private theorem box13176_12_gram10_checked : box13176_12_gram10.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box13176_12_gram10_run (by decide +kernel)

def box13176_12_gram0 : Tree 12 := .split 23 0xb05461baa154705442514051213084b5b17451745074327064b954b754a7b1a751a7a9b6a8b597b451a4a1746372 3 9 (149415746404548) box13176_12_gram1 box13176_12_gram10
private theorem box13176_12_gram0_checked : box13176_12_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_12_start = true :=
  Tree.checkToFrom_split_eq box13176_12_gram0_run box13176_12_gram0_left_eq box13176_12_gram0_right_eq box13176_12_gram1_checked box13176_12_gram10_checked

def box13176_12 : CoherenceTree 12 := .box box13176_12_gram0

theorem box13176_12_checked : box13176_12.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13176_12_gram0)
    box13176_12_start_eq box13176_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
