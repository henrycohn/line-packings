module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

/-! # Gram checks for row 27654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_9_gram2_run : box27654_9_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram1_left

private def box27654_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_left 0 0 0 7 (72883719129266) false).map Grid.toRows)
private def box27654_9_gram2_left : Option (Grid 12) := box27654_9_gram2_leftRows.map Grid.ofRows
private theorem box27654_9_gram2_left_eq : splitChild? row27654Orientation.signs box27654_9_gram1_left 0 0 0 7 (72883719129266) false = box27654_9_gram2_left := by decide +kernel

private def box27654_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_left 0 0 0 7 (72883719129266) true).map Grid.toRows)
private def box27654_9_gram2_right : Option (Grid 12) := box27654_9_gram2_rightRows.map Grid.ofRows
private theorem box27654_9_gram2_right_eq : splitChild? row27654Orientation.signs box27654_9_gram1_left 0 0 0 7 (72883719129266) true = box27654_9_gram2_right := by decide +kernel

private def box27654_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram2_left.bind (run row27654Orientation.signs 25 0x875185418790849054808470872085b7b5a27182708280725021879084902180987097408720708280728790987097408720))).map Grid.toRows)
private def box27654_9_gram3_run0 : Option (Grid 12) := box27654_9_gram3_run0Rows.map Grid.ofRows
private theorem box27654_9_gram3_run0_eq : (box27654_9_gram2_left.bind (run row27654Orientation.signs 25 0x875185418790849054808470872085b7b5a27182708280725021879084902180987097408720708280728790987097408720)) = box27654_9_gram3_run0 := by decide +kernel

private theorem box27654_9_gram3_run : box27654_9_gram2_left.bind (run row27654Orientation.signs 25 0x875185418790849054808470872085b7b5a27182708280725021879084902180987097408720708280728790987097408720) = box27654_9_gram3_run0 :=
  box27654_9_gram3_run0_eq

def box27654_9_gram3 : Tree 12 := .close 25 0x875185418790849054808470872085b7b5a27182708280725021879084902180987097408720708280728790987097408720
private theorem box27654_9_gram3_checked : box27654_9_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram3_run (by decide +kernel)

private def box27654_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram2_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_9_gram4_run0 : Option (Grid 12) := box27654_9_gram4_run0Rows.map Grid.ofRows
private theorem box27654_9_gram4_run0_eq : (box27654_9_gram2_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_9_gram4_run0 := by decide +kernel

private theorem box27654_9_gram4_run : box27654_9_gram2_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_9_gram4_run0 :=
  box27654_9_gram4_run0_eq

private def box27654_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram4_run0 0 0 1 7 (-136998954009864) false).map Grid.toRows)
private def box27654_9_gram4_left : Option (Grid 12) := box27654_9_gram4_leftRows.map Grid.ofRows
private theorem box27654_9_gram4_left_eq : splitChild? row27654Orientation.signs box27654_9_gram4_run0 0 0 1 7 (-136998954009864) false = box27654_9_gram4_left := by decide +kernel

private def box27654_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram4_run0 0 0 1 7 (-136998954009864) true).map Grid.toRows)
private def box27654_9_gram4_right : Option (Grid 12) := box27654_9_gram4_rightRows.map Grid.ofRows
private theorem box27654_9_gram4_right_eq : splitChild? row27654Orientation.signs box27654_9_gram4_run0 0 0 1 7 (-136998954009864) true = box27654_9_gram4_right := by decide +kernel

private def box27654_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_9_gram5_run0 : Option (Grid 12) := box27654_9_gram5_run0Rows.map Grid.ofRows
private theorem box27654_9_gram5_run0_eq : (box27654_9_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_9_gram5_run0 := by decide +kernel

private theorem box27654_9_gram5_run : box27654_9_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_9_gram5_run0 :=
  box27654_9_gram5_run0_eq

def box27654_9_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_9_gram5_checked : box27654_9_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram5_run (by decide +kernel)

private def box27654_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_9_gram6_run0 : Option (Grid 12) := box27654_9_gram6_run0Rows.map Grid.ofRows
private theorem box27654_9_gram6_run0_eq : (box27654_9_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_9_gram6_run0 := by decide +kernel

private theorem box27654_9_gram6_run : box27654_9_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_9_gram6_run0 :=
  box27654_9_gram6_run0_eq

private def box27654_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram6_run0 0 0 0 7 (94655923203470) false).map Grid.toRows)
private def box27654_9_gram6_left : Option (Grid 12) := box27654_9_gram6_leftRows.map Grid.ofRows
private theorem box27654_9_gram6_left_eq : splitChild? row27654Orientation.signs box27654_9_gram6_run0 0 0 0 7 (94655923203470) false = box27654_9_gram6_left := by decide +kernel

private def box27654_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram6_run0 0 0 0 7 (94655923203470) true).map Grid.toRows)
private def box27654_9_gram6_right : Option (Grid 12) := box27654_9_gram6_rightRows.map Grid.ofRows
private theorem box27654_9_gram6_right_eq : splitChild? row27654Orientation.signs box27654_9_gram6_run0 0 0 0 7 (94655923203470) true = box27654_9_gram6_right := by decide +kernel

private def box27654_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram6_left.bind (run row27654Orientation.signs 2 0x80722170))).map Grid.toRows)
private def box27654_9_gram7_run0 : Option (Grid 12) := box27654_9_gram7_run0Rows.map Grid.ofRows
private theorem box27654_9_gram7_run0_eq : (box27654_9_gram6_left.bind (run row27654Orientation.signs 2 0x80722170)) = box27654_9_gram7_run0 := by decide +kernel

private theorem box27654_9_gram7_run : box27654_9_gram6_left.bind (run row27654Orientation.signs 2 0x80722170) = box27654_9_gram7_run0 :=
  box27654_9_gram7_run0_eq

private def box27654_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram7_run0 0 0 1 7 (-118052029485206) false).map Grid.toRows)
private def box27654_9_gram7_left : Option (Grid 12) := box27654_9_gram7_leftRows.map Grid.ofRows
private theorem box27654_9_gram7_left_eq : splitChild? row27654Orientation.signs box27654_9_gram7_run0 0 0 1 7 (-118052029485206) false = box27654_9_gram7_left := by decide +kernel

private def box27654_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram7_run0 0 0 1 7 (-118052029485206) true).map Grid.toRows)
private def box27654_9_gram7_right : Option (Grid 12) := box27654_9_gram7_rightRows.map Grid.ofRows
private theorem box27654_9_gram7_right_eq : splitChild? row27654Orientation.signs box27654_9_gram7_run0 0 0 1 7 (-118052029485206) true = box27654_9_gram7_right := by decide +kernel

private def box27654_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram7_left.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493a4b1a4514051b17098504350a1509540b0a950a985b7a095a0b4b0719870b175a094b542a451425197415041954042b7b287a175917454715071872185212170))).map Grid.toRows)
private def box27654_9_gram8_run0 : Option (Grid 12) := box27654_9_gram8_run0Rows.map Grid.ofRows
private theorem box27654_9_gram8_run0_eq : (box27654_9_gram7_left.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493a4b1a4514051b17098504350a1509540b0a950a985b7a095a0b4b0719870b175a094b542a451425197415041954042b7b287a175917454715071872185212170)) = box27654_9_gram8_run0 := by decide +kernel

private def box27654_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram8_run0.bind (run row27654Orientation.signs 4 0xb0a4a094b0848493))).map Grid.toRows)
private def box27654_9_gram8_run32 : Option (Grid 12) := box27654_9_gram8_run32Rows.map Grid.ofRows
private theorem box27654_9_gram8_run32_eq : (box27654_9_gram8_run0.bind (run row27654Orientation.signs 4 0xb0a4a094b0848493)) = box27654_9_gram8_run32 := by decide +kernel

private theorem box27654_9_gram8_run : box27654_9_gram7_left.bind (run row27654Orientation.signs 36 0xb0a4a094b0848493a4b1a4514051b17098504350a1509540b0a950a985b7a095a0b4b0719870b175a094b542a451425197415041954042b7b287a175917454715071872185212170) = box27654_9_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0xb0a4a094b0848493a4b1a4514051b17098504350a1509540b0a950a985b7a095a0b4b0719870b175a094b542a451425197415041954042b7b287a175917454715071872185212170 box27654_9_gram8_run0_eq (box27654_9_gram8_run32_eq)

def box27654_9_gram8 : Tree 12 := .close 36 0xb0a4a094b0848493a4b1a4514051b17098504350a1509540b0a950a985b7a095a0b4b0719870b175a094b542a451425197415041954042b7b287a175917454715071872185212170
private theorem box27654_9_gram8_checked : box27654_9_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram8_run (by decide +kernel)

private def box27654_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741))).map Grid.toRows)
private def box27654_9_gram9_run0 : Option (Grid 12) := box27654_9_gram9_run0Rows.map Grid.ofRows
private theorem box27654_9_gram9_run0_eq : (box27654_9_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741)) = box27654_9_gram9_run0 := by decide +kernel

private theorem box27654_9_gram9_run : box27654_9_gram7_right.bind (run row27654Orientation.signs 4 0xb287872154719741) = box27654_9_gram9_run0 :=
  box27654_9_gram9_run0_eq

private def box27654_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram9_run0 0 0 0 7 (83769821166368) false).map Grid.toRows)
private def box27654_9_gram9_left : Option (Grid 12) := box27654_9_gram9_leftRows.map Grid.ofRows
private theorem box27654_9_gram9_left_eq : splitChild? row27654Orientation.signs box27654_9_gram9_run0 0 0 0 7 (83769821166368) false = box27654_9_gram9_left := by decide +kernel

private def box27654_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram9_run0 0 0 0 7 (83769821166368) true).map Grid.toRows)
private def box27654_9_gram9_right : Option (Grid 12) := box27654_9_gram9_rightRows.map Grid.ofRows
private theorem box27654_9_gram9_right_eq : splitChild? row27654Orientation.signs box27654_9_gram9_run0 0 0 0 7 (83769821166368) true = box27654_9_gram9_right := by decide +kernel

private def box27654_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram9_left.bind (run row27654Orientation.signs 24 0x8174815454818751845185418490845085b780728541879084909870b5408720b0728072847150218790987021709740))).map Grid.toRows)
private def box27654_9_gram10_run0 : Option (Grid 12) := box27654_9_gram10_run0Rows.map Grid.ofRows
private theorem box27654_9_gram10_run0_eq : (box27654_9_gram9_left.bind (run row27654Orientation.signs 24 0x8174815454818751845185418490845085b780728541879084909870b5408720b0728072847150218790987021709740)) = box27654_9_gram10_run0 := by decide +kernel

private theorem box27654_9_gram10_run : box27654_9_gram9_left.bind (run row27654Orientation.signs 24 0x8174815454818751845185418490845085b780728541879084909870b5408720b0728072847150218790987021709740) = box27654_9_gram10_run0 :=
  box27654_9_gram10_run0_eq

def box27654_9_gram10 : Tree 12 := .close 24 0x8174815454818751845185418490845085b780728541879084909870b5408720b0728072847150218790987021709740
private theorem box27654_9_gram10_checked : box27654_9_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram10_run (by decide +kernel)

private def box27654_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071))).map Grid.toRows)
private def box27654_9_gram11_run0 : Option (Grid 12) := box27654_9_gram11_run0Rows.map Grid.ofRows
private theorem box27654_9_gram11_run0_eq : (box27654_9_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071)) = box27654_9_gram11_run0 := by decide +kernel

private theorem box27654_9_gram11_run : box27654_9_gram9_right.bind (run row27654Orientation.signs 3 0xb175b0725071) = box27654_9_gram11_run0 :=
  box27654_9_gram11_run0_eq

private def box27654_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram11_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27654_9_gram11_left : Option (Grid 12) := box27654_9_gram11_leftRows.map Grid.ofRows
private theorem box27654_9_gram11_left_eq : splitChild? row27654Orientation.signs box27654_9_gram11_run0 0 0 1 7 (-108578567222877) false = box27654_9_gram11_left := by decide +kernel

private def box27654_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram11_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27654_9_gram11_right : Option (Grid 12) := box27654_9_gram11_rightRows.map Grid.ofRows
private theorem box27654_9_gram11_right_eq : splitChild? row27654Orientation.signs box27654_9_gram11_run0 0 0 1 7 (-108578567222877) true = box27654_9_gram11_right := by decide +kernel

private def box27654_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram11_left.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b08490538053847184908450954085b780b7a097b08485938493905380724371b071a4515341504187909870435097409540b175a175547150719741b5418721b17021707310))).map Grid.toRows)
private def box27654_9_gram12_run0 : Option (Grid 12) := box27654_9_gram12_run0Rows.map Grid.ofRows
private theorem box27654_9_gram12_run0_eq : (box27654_9_gram11_left.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b08490538053847184908450954085b780b7a097b08485938493905380724371b071a4515341504187909870435097409540b175a175547150719741b5418721b17021707310)) = box27654_9_gram12_run0 := by decide +kernel

private def box27654_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram12_run0.bind (run row27654Orientation.signs 6 0x90a5a095a0b4b08490538053))).map Grid.toRows)
private def box27654_9_gram12_run32 : Option (Grid 12) := box27654_9_gram12_run32Rows.map Grid.ofRows
private theorem box27654_9_gram12_run32_eq : (box27654_9_gram12_run0.bind (run row27654Orientation.signs 6 0x90a5a095a0b4b08490538053)) = box27654_9_gram12_run32 := by decide +kernel

private theorem box27654_9_gram12_run : box27654_9_gram11_left.bind (run row27654Orientation.signs 38 0x90a5a095a0b4b08490538053847184908450954085b780b7a097b08485938493905380724371b071a4515341504187909870435097409540b175a175547150719741b5418721b17021707310) = box27654_9_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x90a5a095a0b4b08490538053847184908450954085b780b7a097b08485938493905380724371b071a4515341504187909870435097409540b175a175547150719741b5418721b17021707310 box27654_9_gram12_run0_eq (box27654_9_gram12_run32_eq)

def box27654_9_gram12 : Tree 12 := .close 38 0x90a5a095a0b4b08490538053847184908450954085b780b7a097b08485938493905380724371b071a4515341504187909870435097409540b175a175547150719741b5418721b17021707310
private theorem box27654_9_gram12_checked : box27654_9_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram12_run (by decide +kernel)

private def box27654_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram11_right.bind (run row27654Orientation.signs 32 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7b287b0728072b071872187909870327021b7b287b175b97480728790987043509740b54095409753b07173415341504187214350954021b7b17554715071b540))).map Grid.toRows)
private def box27654_9_gram13_run0 : Option (Grid 12) := box27654_9_gram13_run0Rows.map Grid.ofRows
private theorem box27654_9_gram13_run0_eq : (box27654_9_gram11_right.bind (run row27654Orientation.signs 32 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7b287b0728072b071872187909870327021b7b287b175b97480728790987043509740b54095409753b07173415341504187214350954021b7b17554715071b540)) = box27654_9_gram13_run0 := by decide +kernel

private def box27654_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram13_run0.bind (run row27654Orientation.signs 31 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7))).map Grid.toRows)
private def box27654_9_gram13_run32 : Option (Grid 12) := box27654_9_gram13_run32Rows.map Grid.ofRows
private theorem box27654_9_gram13_run32_eq : (box27654_9_gram13_run0.bind (run row27654Orientation.signs 31 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7)) = box27654_9_gram13_run32 := by decide +kernel

private theorem box27654_9_gram13_run : box27654_9_gram11_right.bind (run row27654Orientation.signs 63 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7b287b0728072b071872187909870327021b7b287b175b97480728790987043509740b54095409753b07173415341504187214350954021b7b17554715071b540) = box27654_9_gram13_run32 :=
  run_from_eq row27654Orientation.signs 32 31 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7b287b0728072b071872187909870327021b7b287b175b97480728790987043509740b54095409753b07173415341504187214350954021b7b17554715071b540 box27654_9_gram13_run0_eq (box27654_9_gram13_run32_eq)

def box27654_9_gram13 : Tree 12 := .close 63 0x70b8b09880b780b4b084b983b0728072874184b08475859384938721879084909870b94085b721b7b287b1758493b0728072b352872187909870b54021b7b287b0728072b071872187909870327021b7b287b175b97480728790987043509740b54095409753b07173415341504187214350954021b7b17554715071b540
private theorem box27654_9_gram13_checked : box27654_9_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram13_run (by decide +kernel)

def box27654_9_gram11 : Tree 12 := .split 3 0xb175b0725071 1 7 (-108578567222877) box27654_9_gram12 box27654_9_gram13
private theorem box27654_9_gram11_checked : box27654_9_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram11_run box27654_9_gram11_left_eq box27654_9_gram11_right_eq box27654_9_gram12_checked box27654_9_gram13_checked

def box27654_9_gram9 : Tree 12 := .split 4 0xb287872154719741 0 7 (83769821166368) box27654_9_gram10 box27654_9_gram11
private theorem box27654_9_gram9_checked : box27654_9_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram9_run box27654_9_gram9_left_eq box27654_9_gram9_right_eq box27654_9_gram10_checked box27654_9_gram11_checked

def box27654_9_gram7 : Tree 12 := .split 2 0x80722170 1 7 (-118052029485206) box27654_9_gram8 box27654_9_gram9
private theorem box27654_9_gram7_checked : box27654_9_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram7_run box27654_9_gram7_left_eq box27654_9_gram7_right_eq box27654_9_gram8_checked box27654_9_gram9_checked

private theorem box27654_9_gram14_run : box27654_9_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram6_right

private def box27654_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram6_right 0 0 1 7 (-118052029485206) false).map Grid.toRows)
private def box27654_9_gram14_left : Option (Grid 12) := box27654_9_gram14_leftRows.map Grid.ofRows
private theorem box27654_9_gram14_left_eq : splitChild? row27654Orientation.signs box27654_9_gram6_right 0 0 1 7 (-118052029485206) false = box27654_9_gram14_left := by decide +kernel

private def box27654_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram6_right 0 0 1 7 (-118052029485206) true).map Grid.toRows)
private def box27654_9_gram14_right : Option (Grid 12) := box27654_9_gram14_rightRows.map Grid.ofRows
private theorem box27654_9_gram14_right_eq : splitChild? row27654Orientation.signs box27654_9_gram6_right 0 0 1 7 (-118052029485206) true = box27654_9_gram14_right := by decide +kernel

private def box27654_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram14_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_9_gram15_run0 : Option (Grid 12) := box27654_9_gram15_run0Rows.map Grid.ofRows
private theorem box27654_9_gram15_run0_eq : (box27654_9_gram14_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_9_gram15_run0 := by decide +kernel

private theorem box27654_9_gram15_run : box27654_9_gram14_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_9_gram15_run0 :=
  box27654_9_gram15_run0_eq

def box27654_9_gram15 : Tree 12 := .close 1 0x7210
private theorem box27654_9_gram15_checked : box27654_9_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram15_run (by decide +kernel)

private def box27654_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram14_right.bind (run row27654Orientation.signs 4 0x4350954054715071))).map Grid.toRows)
private def box27654_9_gram16_run0 : Option (Grid 12) := box27654_9_gram16_run0Rows.map Grid.ofRows
private theorem box27654_9_gram16_run0_eq : (box27654_9_gram14_right.bind (run row27654Orientation.signs 4 0x4350954054715071)) = box27654_9_gram16_run0 := by decide +kernel

private theorem box27654_9_gram16_run : box27654_9_gram14_right.bind (run row27654Orientation.signs 4 0x4350954054715071) = box27654_9_gram16_run0 :=
  box27654_9_gram16_run0_eq

private def box27654_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram16_run0 0 0 0 7 (105542025240572) false).map Grid.toRows)
private def box27654_9_gram16_left : Option (Grid 12) := box27654_9_gram16_leftRows.map Grid.ofRows
private theorem box27654_9_gram16_left_eq : splitChild? row27654Orientation.signs box27654_9_gram16_run0 0 0 0 7 (105542025240572) false = box27654_9_gram16_left := by decide +kernel

private def box27654_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram16_run0 0 0 0 7 (105542025240572) true).map Grid.toRows)
private def box27654_9_gram16_right : Option (Grid 12) := box27654_9_gram16_rightRows.map Grid.ofRows
private theorem box27654_9_gram16_right_eq : splitChild? row27654Orientation.signs box27654_9_gram16_run0 0 0 0 7 (105542025240572) true = box27654_9_gram16_right := by decide +kernel

private def box27654_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram16_left.bind (run row27654Orientation.signs 6 0xb072b287b175807287212170))).map Grid.toRows)
private def box27654_9_gram17_run0 : Option (Grid 12) := box27654_9_gram17_run0Rows.map Grid.ofRows
private theorem box27654_9_gram17_run0_eq : (box27654_9_gram16_left.bind (run row27654Orientation.signs 6 0xb072b287b175807287212170)) = box27654_9_gram17_run0 := by decide +kernel

private theorem box27654_9_gram17_run : box27654_9_gram16_left.bind (run row27654Orientation.signs 6 0xb072b287b175807287212170) = box27654_9_gram17_run0 :=
  box27654_9_gram17_run0_eq

private def box27654_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram17_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27654_9_gram17_left : Option (Grid 12) := box27654_9_gram17_leftRows.map Grid.ofRows
private theorem box27654_9_gram17_left_eq : splitChild? row27654Orientation.signs box27654_9_gram17_run0 0 0 1 7 (-108578567222877) false = box27654_9_gram17_left := by decide +kernel

private def box27654_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram17_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27654_9_gram17_right : Option (Grid 12) := box27654_9_gram17_rightRows.map Grid.ofRows
private theorem box27654_9_gram17_right_eq : splitChild? row27654Orientation.signs box27654_9_gram17_run0 0 0 1 7 (-108578567222877) true = box27654_9_gram17_right := by decide +kernel

private def box27654_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram17_left.bind (run row27654Orientation.signs 11 0xa095a0b4b071a4519540b175547150714071b541b170))).map Grid.toRows)
private def box27654_9_gram18_run0 : Option (Grid 12) := box27654_9_gram18_run0Rows.map Grid.ofRows
private theorem box27654_9_gram18_run0_eq : (box27654_9_gram17_left.bind (run row27654Orientation.signs 11 0xa095a0b4b071a4519540b175547150714071b541b170)) = box27654_9_gram18_run0 := by decide +kernel

private theorem box27654_9_gram18_run : box27654_9_gram17_left.bind (run row27654Orientation.signs 11 0xa095a0b4b071a4519540b175547150714071b541b170) = box27654_9_gram18_run0 :=
  box27654_9_gram18_run0_eq

def box27654_9_gram18 : Tree 12 := .close 11 0xa095a0b4b071a4519540b175547150714071b541b170
private theorem box27654_9_gram18_checked : box27654_9_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram18_run (by decide +kernel)

private def box27654_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram17_right.bind (run row27654Orientation.signs 27 0x85baa097a495a0b4b97492539053a8b29740b54095409053b271b0719540b1759053a45153415041b540954097535471b07150717341))).map Grid.toRows)
private def box27654_9_gram19_run0 : Option (Grid 12) := box27654_9_gram19_run0Rows.map Grid.ofRows
private theorem box27654_9_gram19_run0_eq : (box27654_9_gram17_right.bind (run row27654Orientation.signs 27 0x85baa097a495a0b4b97492539053a8b29740b54095409053b271b0719540b1759053a45153415041b540954097535471b07150717341)) = box27654_9_gram19_run0 := by decide +kernel

private theorem box27654_9_gram19_run : box27654_9_gram17_right.bind (run row27654Orientation.signs 27 0x85baa097a495a0b4b97492539053a8b29740b54095409053b271b0719540b1759053a45153415041b540954097535471b07150717341) = box27654_9_gram19_run0 :=
  box27654_9_gram19_run0_eq

private def box27654_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram19_run0 0 0 0 7 (100098974222021) false).map Grid.toRows)
private def box27654_9_gram19_left : Option (Grid 12) := box27654_9_gram19_leftRows.map Grid.ofRows
private theorem box27654_9_gram19_left_eq : splitChild? row27654Orientation.signs box27654_9_gram19_run0 0 0 0 7 (100098974222021) false = box27654_9_gram19_left := by decide +kernel

private def box27654_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram19_run0 0 0 0 7 (100098974222021) true).map Grid.toRows)
private def box27654_9_gram19_right : Option (Grid 12) := box27654_9_gram19_rightRows.map Grid.ofRows
private theorem box27654_9_gram19_right_eq : splitChild? row27654Orientation.signs box27654_9_gram19_run0 0 0 0 7 (100098974222021) true = box27654_9_gram19_right := by decide +kernel

private def box27654_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram19_left.bind (run row27654Orientation.signs 28 0xa974a7549783a7b187b1a751a451a490b1707350a150b0a950a9b9a5a095b175b983b321b9709870b540a097b0723270b170217097407310))).map Grid.toRows)
private def box27654_9_gram20_run0 : Option (Grid 12) := box27654_9_gram20_run0Rows.map Grid.ofRows
private theorem box27654_9_gram20_run0_eq : (box27654_9_gram19_left.bind (run row27654Orientation.signs 28 0xa974a7549783a7b187b1a751a451a490b1707350a150b0a950a9b9a5a095b175b983b321b9709870b540a097b0723270b170217097407310)) = box27654_9_gram20_run0 := by decide +kernel

private theorem box27654_9_gram20_run : box27654_9_gram19_left.bind (run row27654Orientation.signs 28 0xa974a7549783a7b187b1a751a451a490b1707350a150b0a950a9b9a5a095b175b983b321b9709870b540a097b0723270b170217097407310) = box27654_9_gram20_run0 :=
  box27654_9_gram20_run0_eq

def box27654_9_gram20 : Tree 12 := .close 28 0xa974a7549783a7b187b1a751a451a490b1707350a150b0a950a9b9a5a095b175b983b321b9709870b540a097b0723270b170217097407310
private theorem box27654_9_gram20_checked : box27654_9_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram20_run (by decide +kernel)

private def box27654_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram19_right.bind (run row27654Orientation.signs 18 0x90b8b098b9a5b0a5a095b98390539852b0715071b541b321b97092703270b17021707310))).map Grid.toRows)
private def box27654_9_gram21_run0 : Option (Grid 12) := box27654_9_gram21_run0Rows.map Grid.ofRows
private theorem box27654_9_gram21_run0_eq : (box27654_9_gram19_right.bind (run row27654Orientation.signs 18 0x90b8b098b9a5b0a5a095b98390539852b0715071b541b321b97092703270b17021707310)) = box27654_9_gram21_run0 := by decide +kernel

private theorem box27654_9_gram21_run : box27654_9_gram19_right.bind (run row27654Orientation.signs 18 0x90b8b098b9a5b0a5a095b98390539852b0715071b541b321b97092703270b17021707310) = box27654_9_gram21_run0 :=
  box27654_9_gram21_run0_eq

def box27654_9_gram21 : Tree 12 := .close 18 0x90b8b098b9a5b0a5a095b98390539852b0715071b541b321b97092703270b17021707310
private theorem box27654_9_gram21_checked : box27654_9_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram21_run (by decide +kernel)

def box27654_9_gram19 : Tree 12 := .split 27 0x85baa097a495a0b4b97492539053a8b29740b54095409053b271b0719540b1759053a45153415041b540954097535471b07150717341 0 7 (100098974222021) box27654_9_gram20 box27654_9_gram21
private theorem box27654_9_gram19_checked : box27654_9_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram19_run box27654_9_gram19_left_eq box27654_9_gram19_right_eq box27654_9_gram20_checked box27654_9_gram21_checked

def box27654_9_gram17 : Tree 12 := .split 6 0xb072b287b175807287212170 1 7 (-108578567222877) box27654_9_gram18 box27654_9_gram19
private theorem box27654_9_gram17_checked : box27654_9_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram17_run box27654_9_gram17_left_eq box27654_9_gram17_right_eq box27654_9_gram18_checked box27654_9_gram19_checked

private def box27654_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram16_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_9_gram22_run0 : Option (Grid 12) := box27654_9_gram22_run0Rows.map Grid.ofRows
private theorem box27654_9_gram22_run0_eq : (box27654_9_gram16_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_9_gram22_run0 := by decide +kernel

private theorem box27654_9_gram22_run : box27654_9_gram16_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_9_gram22_run0 :=
  box27654_9_gram22_run0_eq

def box27654_9_gram22 : Tree 12 := .close 1 0x7210
private theorem box27654_9_gram22_checked : box27654_9_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram22_run (by decide +kernel)

def box27654_9_gram16 : Tree 12 := .split 4 0x4350954054715071 0 7 (105542025240572) box27654_9_gram17 box27654_9_gram22
private theorem box27654_9_gram16_checked : box27654_9_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram16_run box27654_9_gram16_left_eq box27654_9_gram16_right_eq box27654_9_gram17_checked box27654_9_gram22_checked

def box27654_9_gram14 : Tree 12 := .split 0 0x0 1 7 (-118052029485206) box27654_9_gram15 box27654_9_gram16
private theorem box27654_9_gram14_checked : box27654_9_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram14_run box27654_9_gram14_left_eq box27654_9_gram14_right_eq box27654_9_gram15_checked box27654_9_gram16_checked

def box27654_9_gram6 : Tree 12 := .split 2 0x95415471 0 7 (94655923203470) box27654_9_gram7 box27654_9_gram14
private theorem box27654_9_gram6_checked : box27654_9_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram6_run box27654_9_gram6_left_eq box27654_9_gram6_right_eq box27654_9_gram7_checked box27654_9_gram14_checked

def box27654_9_gram4 : Tree 12 := .split 1 0xb074 1 7 (-136998954009864) box27654_9_gram5 box27654_9_gram6
private theorem box27654_9_gram4_checked : box27654_9_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram4_run box27654_9_gram4_left_eq box27654_9_gram4_right_eq box27654_9_gram5_checked box27654_9_gram6_checked

def box27654_9_gram2 : Tree 12 := .split 0 0x0 0 7 (72883719129266) box27654_9_gram3 box27654_9_gram4
theorem box27654_9_gram2_checked : box27654_9_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram2_run box27654_9_gram2_left_eq box27654_9_gram2_right_eq box27654_9_gram3_checked box27654_9_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
