module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram56_left.bind (run row22839Orientation.signs 8 0x64906052753273518051325065405310))).map Grid.toRows)
private def box22839_13_gram57_run0 : Option (Grid 12) := box22839_13_gram57_run0Rows.map Grid.ofRows
private theorem box22839_13_gram57_run0_eq : (box22839_13_gram56_left.bind (run row22839Orientation.signs 8 0x64906052753273518051325065405310)) = box22839_13_gram57_run0 := by decide +kernel

private theorem box22839_13_gram57_run : box22839_13_gram56_left.bind (run row22839Orientation.signs 8 0x64906052753273518051325065405310) = box22839_13_gram57_run0 :=
  box22839_13_gram57_run0_eq

private def box22839_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram57_run0 0 0 4 5 (122356058917445) false).map Grid.toRows)
private def box22839_13_gram57_left : Option (Grid 12) := box22839_13_gram57_leftRows.map Grid.ofRows
private theorem box22839_13_gram57_left_eq : splitChild? row22839Orientation.signs box22839_13_gram57_run0 0 0 4 5 (122356058917445) false = box22839_13_gram57_left := by decide +kernel

private def box22839_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram57_run0 0 0 4 5 (122356058917445) true).map Grid.toRows)
private def box22839_13_gram57_right : Option (Grid 12) := box22839_13_gram57_rightRows.map Grid.ofRows
private theorem box22839_13_gram57_right_eq : splitChild? row22839Orientation.signs box22839_13_gram57_run0 0 0 4 5 (122356058917445) true = box22839_13_gram57_right := by decide +kernel

private def box22839_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram57_left.bind (run row22839Orientation.signs 9 0xb460b062b2656540a587a743a04343514051))).map Grid.toRows)
private def box22839_13_gram58_run0 : Option (Grid 12) := box22839_13_gram58_run0Rows.map Grid.ofRows
private theorem box22839_13_gram58_run0_eq : (box22839_13_gram57_left.bind (run row22839Orientation.signs 9 0xb460b062b2656540a587a743a04343514051)) = box22839_13_gram58_run0 := by decide +kernel

private theorem box22839_13_gram58_run : box22839_13_gram57_left.bind (run row22839Orientation.signs 9 0xb460b062b2656540a587a743a04343514051) = box22839_13_gram58_run0 :=
  box22839_13_gram58_run0_eq

private def box22839_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram58_run0 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22839_13_gram58_left : Option (Grid 12) := box22839_13_gram58_leftRows.map Grid.ofRows
private theorem box22839_13_gram58_left_eq : splitChild? row22839Orientation.signs box22839_13_gram58_run0 0 0 0 5 (184839285027344) false = box22839_13_gram58_left := by decide +kernel

private def box22839_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram58_run0 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22839_13_gram58_right : Option (Grid 12) := box22839_13_gram58_rightRows.map Grid.ofRows
private theorem box22839_13_gram58_right_eq : splitChild? row22839Orientation.signs box22839_13_gram58_run0 0 0 0 5 (184839285027344) true = box22839_13_gram58_right := by decide +kernel

private def box22839_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram58_left.bind (run row22839Orientation.signs 32 0x8754854184bab8a4b854b4a0b46084bab8958475b054a05498536490b960b4609540b9a6a574b0548573a743b062605275327351435140518531325065405310))).map Grid.toRows)
private def box22839_13_gram59_run0 : Option (Grid 12) := box22839_13_gram59_run0Rows.map Grid.ofRows
private theorem box22839_13_gram59_run0_eq : (box22839_13_gram58_left.bind (run row22839Orientation.signs 32 0x8754854184bab8a4b854b4a0b46084bab8958475b054a05498536490b960b4609540b9a6a574b0548573a743b062605275327351435140518531325065405310)) = box22839_13_gram59_run0 := by decide +kernel

private theorem box22839_13_gram59_run : box22839_13_gram58_left.bind (run row22839Orientation.signs 32 0x8754854184bab8a4b854b4a0b46084bab8958475b054a05498536490b960b4609540b9a6a574b0548573a743b062605275327351435140518531325065405310) = box22839_13_gram59_run0 :=
  box22839_13_gram59_run0_eq

def box22839_13_gram59 : Tree 12 := .close 32 0x8754854184bab8a4b854b4a0b46084bab8958475b054a05498536490b960b4609540b9a6a574b0548573a743b062605275327351435140518531325065405310
private theorem box22839_13_gram59_checked : box22839_13_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram59_run (by decide +kernel)

private def box22839_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram58_right.bind (run row22839Orientation.signs 32 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460b095a784a5747154b054a743b06260527532b4609540654084303210b9a6a6b573858475b265a5748053a7436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_13_gram60_run0 : Option (Grid 12) := box22839_13_gram60_run0Rows.map Grid.ofRows
private theorem box22839_13_gram60_run0_eq : (box22839_13_gram58_right.bind (run row22839Orientation.signs 32 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460b095a784a5747154b054a743b06260527532b4609540654084303210b9a6a6b573858475b265a5748053a7436052753273514351405185313250215065405310)) = box22839_13_gram60_run0 := by decide +kernel

private def box22839_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram60_run0.bind (run row22839Orientation.signs 31 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460))).map Grid.toRows)
private def box22839_13_gram60_run32 : Option (Grid 12) := box22839_13_gram60_run32Rows.map Grid.ofRows
private theorem box22839_13_gram60_run32_eq : (box22839_13_gram60_run0.bind (run row22839Orientation.signs 31 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460)) = box22839_13_gram60_run32 := by decide +kernel

private theorem box22839_13_gram60_run : box22839_13_gram58_right.bind (run row22839Orientation.signs 63 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460b095a784a5747154b054a743b06260527532b4609540654084303210b9a6a6b573858475b265a5748053a7436052753273514351405185313250215065405310) = box22839_13_gram60_run32 :=
  run_from_eq row22839Orientation.signs 32 31 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460b095a784a5747154b054a743b06260527532b4609540654084303210b9a6a6b573858475b265a5748053a7436052753273514351405185313250215065405310 box22839_13_gram60_run0_eq (box22839_13_gram60_run32_eq)

def box22839_13_gram60 : Tree 12 := .close 63 0xb85485438541b46084bab4a88475b8a48574b854b0548541b4a0b46084bab8a4b854b054a054b4a0b46084bab895a574b054a054985385716490b960b460b095a784a5747154b054a743b06260527532b4609540654084303210b9a6a6b573858475b265a5748053a7436052753273514351405185313250215065405310
private theorem box22839_13_gram60_checked : box22839_13_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram60_run (by decide +kernel)

def box22839_13_gram58 : Tree 12 := .split 9 0xb460b062b2656540a587a743a04343514051 0 5 (184839285027344) box22839_13_gram59 box22839_13_gram60
private theorem box22839_13_gram58_checked : box22839_13_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram58_run box22839_13_gram58_left_eq box22839_13_gram58_right_eq box22839_13_gram59_checked box22839_13_gram60_checked

private def box22839_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram57_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_13_gram61_run0 : Option (Grid 12) := box22839_13_gram61_run0Rows.map Grid.ofRows
private theorem box22839_13_gram61_run0_eq : (box22839_13_gram57_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_13_gram61_run0 := by decide +kernel

private theorem box22839_13_gram61_run : box22839_13_gram57_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_13_gram61_run0 :=
  box22839_13_gram61_run0_eq

private def box22839_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram61_run0 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22839_13_gram61_left : Option (Grid 12) := box22839_13_gram61_leftRows.map Grid.ofRows
private theorem box22839_13_gram61_left_eq : splitChild? row22839Orientation.signs box22839_13_gram61_run0 0 0 0 5 (184839285027344) false = box22839_13_gram61_left := by decide +kernel

private def box22839_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram61_run0 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22839_13_gram61_right : Option (Grid 12) := box22839_13_gram61_rightRows.map Grid.ofRows
private theorem box22839_13_gram61_right_eq : splitChild? row22839Orientation.signs box22839_13_gram61_run0 0 0 0 5 (184839285027344) true = box22839_13_gram61_right := by decide +kernel

private def box22839_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram61_left.bind (run row22839Orientation.signs 32 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a0549853975380537532b960b46084303210a587b9a6b05485738053a743b0626490b46073858475b2656052753273514351b0514051853132502150954065405310))).map Grid.toRows)
private def box22839_13_gram62_run0 : Option (Grid 12) := box22839_13_gram62_run0Rows.map Grid.ofRows
private theorem box22839_13_gram62_run0_eq : (box22839_13_gram61_left.bind (run row22839Orientation.signs 32 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a0549853975380537532b960b46084303210a587b9a6b05485738053a743b0626490b46073858475b2656052753273514351b0514051853132502150954065405310)) = box22839_13_gram62_run0 := by decide +kernel

private def box22839_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram62_run0.bind (run row22839Orientation.signs 13 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a054))).map Grid.toRows)
private def box22839_13_gram62_run32 : Option (Grid 12) := box22839_13_gram62_run32Rows.map Grid.ofRows
private theorem box22839_13_gram62_run32_eq : (box22839_13_gram62_run0.bind (run row22839Orientation.signs 13 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a054)) = box22839_13_gram62_run32 := by decide +kernel

private theorem box22839_13_gram62_run : box22839_13_gram61_left.bind (run row22839Orientation.signs 45 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a0549853975380537532b960b46084303210a587b9a6b05485738053a743b0626490b46073858475b2656052753273514351b0514051853132502150954065405310) = box22839_13_gram62_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a0549853975380537532b960b46084303210a587b9a6b05485738053a743b0626490b46073858475b2656052753273514351b0514051853132502150954065405310 box22839_13_gram62_run0_eq (box22839_13_gram62_run32_eq)

def box22839_13_gram62 : Tree 12 := .close 45 0xb0a4a084b054b4a0b46084baa098b895b8a4a974a754b054a0549853975380537532b960b46084303210a587b9a6b05485738053a743b0626490b46073858475b2656052753273514351b0514051853132502150954065405310
private theorem box22839_13_gram62_checked : box22839_13_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram62_run (by decide +kernel)

private def box22839_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram61_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b2657154b0437532954065409240b3544253435140518531b460425032505310))).map Grid.toRows)
private def box22839_13_gram63_run0 : Option (Grid 12) := box22839_13_gram63_run0Rows.map Grid.ofRows
private theorem box22839_13_gram63_run0_eq : (box22839_13_gram61_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b2657154b0437532954065409240b3544253435140518531b460425032505310)) = box22839_13_gram63_run0 := by decide +kernel

private def box22839_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram63_run0.bind (run row22839Orientation.signs 11 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574))).map Grid.toRows)
private def box22839_13_gram63_run32 : Option (Grid 12) := box22839_13_gram63_run32Rows.map Grid.ofRows
private theorem box22839_13_gram63_run32_eq : (box22839_13_gram63_run0.bind (run row22839Orientation.signs 11 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574)) = box22839_13_gram63_run32 := by decide +kernel

private theorem box22839_13_gram63_run : box22839_13_gram61_right.bind (run row22839Orientation.signs 43 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b2657154b0437532954065409240b3544253435140518531b460425032505310) = box22839_13_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b2657154b0437532954065409240b3544253435140518531b460425032505310 box22839_13_gram63_run0_eq (box22839_13_gram63_run32_eq)

def box22839_13_gram63 : Tree 12 := .close 43 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b2657154b0437532954065409240b3544253435140518531b460425032505310
private theorem box22839_13_gram63_checked : box22839_13_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram63_run (by decide +kernel)

def box22839_13_gram61 : Tree 12 := .split 1 0x4051 0 5 (184839285027344) box22839_13_gram62 box22839_13_gram63
private theorem box22839_13_gram61_checked : box22839_13_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram61_run box22839_13_gram61_left_eq box22839_13_gram61_right_eq box22839_13_gram62_checked box22839_13_gram63_checked

def box22839_13_gram57 : Tree 12 := .split 8 0x64906052753273518051325065405310 4 5 (122356058917445) box22839_13_gram58 box22839_13_gram61
theorem box22839_13_gram57_checked : box22839_13_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram57_run box22839_13_gram57_left_eq box22839_13_gram57_right_eq box22839_13_gram58_checked box22839_13_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
