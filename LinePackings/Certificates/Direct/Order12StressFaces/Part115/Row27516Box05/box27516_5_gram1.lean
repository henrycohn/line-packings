module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box05.Bounds

/-! # Gram checks for row 27516 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_5_gram1_run : box27516_5_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram0_left

private def box27516_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram0_left 0 0 1 9 (96794104974307) false).map Grid.toRows)
private def box27516_5_gram1_left : Option (Grid 12) := box27516_5_gram1_leftRows.map Grid.ofRows
private theorem box27516_5_gram1_left_eq : splitChild? row27516Orientation.signs box27516_5_gram0_left 0 0 1 9 (96794104974307) false = box27516_5_gram1_left := by decide +kernel

private def box27516_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram0_left 0 0 1 9 (96794104974307) true).map Grid.toRows)
private def box27516_5_gram1_right : Option (Grid 12) := box27516_5_gram1_rightRows.map Grid.ofRows
private theorem box27516_5_gram1_right_eq : splitChild? row27516Orientation.signs box27516_5_gram0_left 0 0 1 9 (96794104974307) true = box27516_5_gram1_right := by decide +kernel

private def box27516_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram1_left.bind (run row27516Orientation.signs 4 0x7194609481939641))).map Grid.toRows)
private def box27516_5_gram2_run0 : Option (Grid 12) := box27516_5_gram2_run0Rows.map Grid.ofRows
private theorem box27516_5_gram2_run0_eq : (box27516_5_gram1_left.bind (run row27516Orientation.signs 4 0x7194609481939641)) = box27516_5_gram2_run0 := by decide +kernel

private theorem box27516_5_gram2_run : box27516_5_gram1_left.bind (run row27516Orientation.signs 4 0x7194609481939641) = box27516_5_gram2_run0 :=
  box27516_5_gram2_run0_eq

private def box27516_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram2_run0 0 0 5 9 (-145105934838599) false).map Grid.toRows)
private def box27516_5_gram2_left : Option (Grid 12) := box27516_5_gram2_leftRows.map Grid.ofRows
private theorem box27516_5_gram2_left_eq : splitChild? row27516Orientation.signs box27516_5_gram2_run0 0 0 5 9 (-145105934838599) false = box27516_5_gram2_left := by decide +kernel

private def box27516_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram2_run0 0 0 5 9 (-145105934838599) true).map Grid.toRows)
private def box27516_5_gram2_right : Option (Grid 12) := box27516_5_gram2_rightRows.map Grid.ofRows
private theorem box27516_5_gram2_right_eq : splitChild? row27516Orientation.signs box27516_5_gram2_run0 0 0 5 9 (-145105934838599) true = box27516_5_gram2_right := by decide +kernel

private def box27516_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram2_left.bind (run row27516Orientation.signs 32 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b895859463946094b76496548593a493a983b453706254918741903176409510a398a198a6b591a56094918496548493a983ba53504140319510a398a1984395a9535491))).map Grid.toRows)
private def box27516_5_gram3_run0 : Option (Grid 12) := box27516_5_gram3_run0Rows.map Grid.ofRows
private theorem box27516_5_gram3_run0_eq : (box27516_5_gram2_left.bind (run row27516Orientation.signs 32 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b895859463946094b76496548593a493a983b453706254918741903176409510a398a198a6b591a56094918496548493a983ba53504140319510a398a1984395a9535491)) = box27516_5_gram3_run0 := by decide +kernel

private def box27516_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram3_run0.bind (run row27516Orientation.signs 32 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b8958594))).map Grid.toRows)
private def box27516_5_gram3_run32 : Option (Grid 12) := box27516_5_gram3_run32Rows.map Grid.ofRows
private theorem box27516_5_gram3_run32_eq : (box27516_5_gram3_run0.bind (run row27516Orientation.signs 32 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b8958594)) = box27516_5_gram3_run32 := by decide +kernel

private def box27516_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram3_run32.bind (run row27516Orientation.signs 18 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073))).map Grid.toRows)
private def box27516_5_gram3_run64 : Option (Grid 12) := box27516_5_gram3_run64Rows.map Grid.ofRows
private theorem box27516_5_gram3_run64_eq : (box27516_5_gram3_run32.bind (run row27516Orientation.signs 18 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073)) = box27516_5_gram3_run64 := by decide +kernel

private theorem box27516_5_gram3_run : box27516_5_gram2_left.bind (run row27516Orientation.signs 82 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b895859463946094b76496548593a493a983b453706254918741903176409510a398a198a6b591a56094918496548493a983ba53504140319510a398a1984395a9535491) = box27516_5_gram3_run64 :=
  run_from_eq row27516Orientation.signs 32 50 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b895859463946094b76496548593a493a983b453706254918741903176409510a398a198a6b591a56094918496548493a983ba53504140319510a398a1984395a9535491 box27516_5_gram3_run0_eq (run_from_eq row27516Orientation.signs 32 18 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b8958594 box27516_5_gram3_run32_eq (box27516_5_gram3_run64_eq))

def box27516_5_gram3 : Tree 12 := .close 82 0x9641612060a7a09796b591a5a67465747654a6b376b365b3b7a375a3a493a983a083a073706254918091a4709510a39891a5ba956094735476b3b7a375a3a983a083706254918091a051734150419031719076409510b7a875a8a39891a5ba95b895859463946094b76496548593a493a983b453706254918741903176409510a398a198a6b591a56094918496548493a983ba53504140319510a398a1984395a9535491
private theorem box27516_5_gram3_checked : box27516_5_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram3_run (by decide +kernel)

private def box27516_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram2_right.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_5_gram4_run0 : Option (Grid 12) := box27516_5_gram4_run0Rows.map Grid.ofRows
private theorem box27516_5_gram4_run0_eq : (box27516_5_gram2_right.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_5_gram4_run0 := by decide +kernel

private theorem box27516_5_gram4_run : box27516_5_gram2_right.bind (run row27516Orientation.signs 1 0x65b9) = box27516_5_gram4_run0 :=
  box27516_5_gram4_run0_eq

private def box27516_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram4_run0 0 0 1 9 (72854364494899) false).map Grid.toRows)
private def box27516_5_gram4_left : Option (Grid 12) := box27516_5_gram4_leftRows.map Grid.ofRows
private theorem box27516_5_gram4_left_eq : splitChild? row27516Orientation.signs box27516_5_gram4_run0 0 0 1 9 (72854364494899) false = box27516_5_gram4_left := by decide +kernel

private def box27516_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram4_run0 0 0 1 9 (72854364494899) true).map Grid.toRows)
private def box27516_5_gram4_right : Option (Grid 12) := box27516_5_gram4_rightRows.map Grid.ofRows
private theorem box27516_5_gram4_right_eq : splitChild? row27516Orientation.signs box27516_5_gram4_run0 0 0 1 9 (72854364494899) true = box27516_5_gram4_right := by decide +kernel

private def box27516_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram4_left.bind (run row27516Orientation.signs 32 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b26192618261874196417341403186217190219092708270974092306120321073a863946094918465b3849370628691769143918741964171902160612086106394819471946094918470627691849143918091409196419041))).map Grid.toRows)
private def box27516_5_gram5_run0 : Option (Grid 12) := box27516_5_gram5_run0Rows.map Grid.ofRows
private theorem box27516_5_gram5_run0_eq : (box27516_5_gram4_left.bind (run row27516Orientation.signs 32 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b26192618261874196417341403186217190219092708270974092306120321073a863946094918465b3849370628691769143918741964171902160612086106394819471946094918470627691849143918091409196419041)) = box27516_5_gram5_run0 := by decide +kernel

private def box27516_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram5_run0.bind (run row27516Orientation.signs 32 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b261926182618741964173414031862171902190927082709740))).map Grid.toRows)
private def box27516_5_gram5_run32 : Option (Grid 12) := box27516_5_gram5_run32Rows.map Grid.ofRows
private theorem box27516_5_gram5_run32_eq : (box27516_5_gram5_run0.bind (run row27516Orientation.signs 32 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b261926182618741964173414031862171902190927082709740)) = box27516_5_gram5_run32 := by decide +kernel

private def box27516_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram5_run32.bind (run row27516Orientation.signs 9 0x87a575b3b763b75385615361874173418621))).map Grid.toRows)
private def box27516_5_gram5_run64 : Option (Grid 12) := box27516_5_gram5_run64Rows.map Grid.ofRows
private theorem box27516_5_gram5_run64_eq : (box27516_5_gram5_run32.bind (run row27516Orientation.signs 9 0x87a575b3b763b75385615361874173418621)) = box27516_5_gram5_run64 := by decide +kernel

private theorem box27516_5_gram5_run : box27516_5_gram4_left.bind (run row27516Orientation.signs 73 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b26192618261874196417341403186217190219092708270974092306120321073a863946094918465b3849370628691769143918741964171902160612086106394819471946094918470627691849143918091409196419041) = box27516_5_gram5_run64 :=
  run_from_eq row27516Orientation.signs 32 41 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b26192618261874196417341403186217190219092708270974092306120321073a863946094918465b3849370628691769143918741964171902160612086106394819471946094918470627691849143918091409196419041 box27516_5_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 9 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b261926182618741964173414031862171902190927082709740 box27516_5_gram5_run32_eq (box27516_5_gram5_run64_eq))

def box27516_5_gram5 : Tree 12 := .close 73 0x87a575b3b763b7538561536187417341862163217190219097406120321075a873a885a7609465b37563b762706276914391928185615361b26192618261874196417341403186217190219092708270974092306120321073a863946094918465b3849370628691769143918741964171902160612086106394819471946094918470627691849143918091409196419041
private theorem box27516_5_gram5_checked : box27516_5_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram5_run (by decide +kernel)

private def box27516_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram4_right.bind (run row27516Orientation.signs 6 0x609481937062769196419031))).map Grid.toRows)
private def box27516_5_gram6_run0 : Option (Grid 12) := box27516_5_gram6_run0Rows.map Grid.ofRows
private theorem box27516_5_gram6_run0_eq : (box27516_5_gram4_right.bind (run row27516Orientation.signs 6 0x609481937062769196419031)) = box27516_5_gram6_run0 := by decide +kernel

private theorem box27516_5_gram6_run : box27516_5_gram4_right.bind (run row27516Orientation.signs 6 0x609481937062769196419031) = box27516_5_gram6_run0 :=
  box27516_5_gram6_run0_eq

private def box27516_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram6_run0 0 0 5 9 (-124411298331949) false).map Grid.toRows)
private def box27516_5_gram6_left : Option (Grid 12) := box27516_5_gram6_leftRows.map Grid.ofRows
private theorem box27516_5_gram6_left_eq : splitChild? row27516Orientation.signs box27516_5_gram6_run0 0 0 5 9 (-124411298331949) false = box27516_5_gram6_left := by decide +kernel

private def box27516_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram6_run0 0 0 5 9 (-124411298331949) true).map Grid.toRows)
private def box27516_5_gram6_right : Option (Grid 12) := box27516_5_gram6_rightRows.map Grid.ofRows
private theorem box27516_5_gram6_right_eq : splitChild? row27516Orientation.signs box27516_5_gram6_run0 0 0 5 9 (-124411298331949) true = box27516_5_gram6_right := by decide +kernel

private def box27516_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram6_left.bind (run row27516Orientation.signs 16 0x706276917190a398a983706276917190a398b895b195609496548593a9535491))).map Grid.toRows)
private def box27516_5_gram7_run0 : Option (Grid 12) := box27516_5_gram7_run0Rows.map Grid.ofRows
private theorem box27516_5_gram7_run0_eq : (box27516_5_gram6_left.bind (run row27516Orientation.signs 16 0x706276917190a398a983706276917190a398b895b195609496548593a9535491)) = box27516_5_gram7_run0 := by decide +kernel

private theorem box27516_5_gram7_run : box27516_5_gram6_left.bind (run row27516Orientation.signs 16 0x706276917190a398a983706276917190a398b895b195609496548593a9535491) = box27516_5_gram7_run0 :=
  box27516_5_gram7_run0_eq

private def box27516_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram7_run0 0 0 1 9 (84824234734603) false).map Grid.toRows)
private def box27516_5_gram7_left : Option (Grid 12) := box27516_5_gram7_leftRows.map Grid.ofRows
private theorem box27516_5_gram7_left_eq : splitChild? row27516Orientation.signs box27516_5_gram7_run0 0 0 1 9 (84824234734603) false = box27516_5_gram7_left := by decide +kernel

private def box27516_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram7_run0 0 0 1 9 (84824234734603) true).map Grid.toRows)
private def box27516_5_gram7_right : Option (Grid 12) := box27516_5_gram7_rightRows.map Grid.ofRows
private theorem box27516_5_gram7_right_eq : splitChild? row27516Orientation.signs box27516_5_gram7_run0 0 0 1 9 (84824234734603) true = box27516_5_gram7_right := by decide +kernel

private def box27516_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram7_left.bind (run row27516Orientation.signs 32 0x96b5657465b375a3756396417341612073a8a3986394609465b3a9838741964140317190a970a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190))).map Grid.toRows)
private def box27516_5_gram8_run0 : Option (Grid 12) := box27516_5_gram8_run0Rows.map Grid.ofRows
private theorem box27516_5_gram8_run0_eq : (box27516_5_gram7_left.bind (run row27516Orientation.signs 32 0x96b5657465b375a3756396417341612073a8a3986394609465b3a9838741964140317190a970a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190)) = box27516_5_gram8_run0 := by decide +kernel

private def box27516_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram8_run0.bind (run row27516Orientation.signs 5 0x96b5657465b375a37563))).map Grid.toRows)
private def box27516_5_gram8_run32 : Option (Grid 12) := box27516_5_gram8_run32Rows.map Grid.ofRows
private theorem box27516_5_gram8_run32_eq : (box27516_5_gram8_run0.bind (run row27516Orientation.signs 5 0x96b5657465b375a37563)) = box27516_5_gram8_run32 := by decide +kernel

private theorem box27516_5_gram8_run : box27516_5_gram7_left.bind (run row27516Orientation.signs 37 0x96b5657465b375a3756396417341612073a8a3986394609465b3a9838741964140317190a970a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190) = box27516_5_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 5 0x96b5657465b375a3756396417341612073a8a3986394609465b3a9838741964140317190a970a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190 box27516_5_gram8_run0_eq (box27516_5_gram8_run32_eq)

def box27516_5_gram8 : Tree 12 := .close 37 0x96b5657465b375a3756396417341612073a8a3986394609465b3a9838741964140317190a970a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190
private theorem box27516_5_gram8_checked : box27516_5_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram8_run (by decide +kernel)

private def box27516_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram9_run0 : Option (Grid 12) := box27516_5_gram9_run0Rows.map Grid.ofRows
private theorem box27516_5_gram9_run0_eq : (box27516_5_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram9_run0 := by decide +kernel

private theorem box27516_5_gram9_run : box27516_5_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram9_run0 :=
  box27516_5_gram9_run0_eq

def box27516_5_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram9_checked : box27516_5_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram9_run (by decide +kernel)

def box27516_5_gram7 : Tree 12 := .split 16 0x706276917190a398a983706276917190a398b895b195609496548593a9535491 1 9 (84824234734603) box27516_5_gram8 box27516_5_gram9
private theorem box27516_5_gram7_checked : box27516_5_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram7_run box27516_5_gram7_left_eq box27516_5_gram7_right_eq box27516_5_gram8_checked box27516_5_gram9_checked

private theorem box27516_5_gram10_run : box27516_5_gram6_right.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram6_right :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram6_right

private def box27516_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram6_right 0 0 1 9 (84824234734603) false).map Grid.toRows)
private def box27516_5_gram10_left : Option (Grid 12) := box27516_5_gram10_leftRows.map Grid.ofRows
private theorem box27516_5_gram10_left_eq : splitChild? row27516Orientation.signs box27516_5_gram6_right 0 0 1 9 (84824234734603) false = box27516_5_gram10_left := by decide +kernel

private def box27516_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram6_right 0 0 1 9 (84824234734603) true).map Grid.toRows)
private def box27516_5_gram10_right : Option (Grid 12) := box27516_5_gram10_rightRows.map Grid.ofRows
private theorem box27516_5_gram10_right_eq : splitChild? row27516Orientation.signs box27516_5_gram6_right 0 0 1 9 (84824234734603) true = box27516_5_gram10_right := by decide +kernel

private def box27516_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram10_left.bind (run row27516Orientation.signs 32 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a97092708270974092306120321063946094a0547062869176918491874196414031719021606120861060948193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_5_gram11_run0 : Option (Grid 12) := box27516_5_gram11_run0Rows.map Grid.ofRows
private theorem box27516_5_gram11_run0_eq : (box27516_5_gram10_left.bind (run row27516Orientation.signs 32 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a97092708270974092306120321063946094a0547062869176918491874196414031719021606120861060948193a0837062769154914391809150914091964190317190)) = box27516_5_gram11_run0 := by decide +kernel

private def box27516_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram11_run0.bind (run row27516Orientation.signs 32 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a9709270))).map Grid.toRows)
private def box27516_5_gram11_run32 : Option (Grid 12) := box27516_5_gram11_run32Rows.map Grid.ofRows
private theorem box27516_5_gram11_run32_eq : (box27516_5_gram11_run0.bind (run row27516Orientation.signs 32 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a9709270)) = box27516_5_gram11_run32 := by decide +kernel

private def box27516_5_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram11_run32.bind (run row27516Orientation.signs 23 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b7637563))).map Grid.toRows)
private def box27516_5_gram11_run64 : Option (Grid 12) := box27516_5_gram11_run64Rows.map Grid.ofRows
private theorem box27516_5_gram11_run64_eq : (box27516_5_gram11_run32.bind (run row27516Orientation.signs 23 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b7637563)) = box27516_5_gram11_run64 := by decide +kernel

private theorem box27516_5_gram11_run : box27516_5_gram10_left.bind (run row27516Orientation.signs 87 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a97092708270974092306120321063946094a0547062869176918491874196414031719021606120861060948193a0837062769154914391809150914091964190317190) = box27516_5_gram11_run64 :=
  run_from_eq row27516Orientation.signs 32 55 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a97092708270974092306120321063946094a0547062869176918491874196414031719021606120861060948193a0837062769154914391809150914091964190317190 box27516_5_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 23 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a9709270 box27516_5_gram11_run32_eq (box27516_5_gram11_run64_eq))

def box27516_5_gram11 : Tree 12 := .close 87 0xa398a3b7ba95a983ba73b763b7537341632171902190a97097406120321075a873a8a3986094a983a073b763756370627691856192618741964173419231862171902190a970974092306120321073a8a3986394609465b3706276919281826187419641864171902190a97092708270974092306120321063946094a0547062869176918491874196414031719021606120861060948193a0837062769154914391809150914091964190317190
private theorem box27516_5_gram11_checked : box27516_5_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram11_run (by decide +kernel)

private def box27516_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram10_right.bind (run row27516Orientation.signs 32 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a3986094a054706276918491809187414031a4907190a970b1956094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_5_gram12_run0 : Option (Grid 12) := box27516_5_gram12_run0Rows.map Grid.ofRows
private theorem box27516_5_gram12_run0_eq : (box27516_5_gram10_right.bind (run row27516Orientation.signs 32 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a3986094a054706276918491809187414031a4907190a970b1956094a05484938193a0837062769154914391809150914091964190317190)) = box27516_5_gram12_run0 := by decide +kernel

private def box27516_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram12_run0.bind (run row27516Orientation.signs 32 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a970))).map Grid.toRows)
private def box27516_5_gram12_run32 : Option (Grid 12) := box27516_5_gram12_run32Rows.map Grid.ofRows
private theorem box27516_5_gram12_run32_eq : (box27516_5_gram12_run0.bind (run row27516Orientation.signs 32 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a970)) = box27516_5_gram12_run32 := by decide +kernel

private def box27516_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram12_run32.bind (run row27516Orientation.signs 12 0x65215290219092606120521065b95297509792b696b56094))).map Grid.toRows)
private def box27516_5_gram12_run64 : Option (Grid 12) := box27516_5_gram12_run64Rows.map Grid.ofRows
private theorem box27516_5_gram12_run64_eq : (box27516_5_gram12_run32.bind (run row27516Orientation.signs 12 0x65215290219092606120521065b95297509792b696b56094)) = box27516_5_gram12_run64 := by decide +kernel

private theorem box27516_5_gram12_run : box27516_5_gram10_right.bind (run row27516Orientation.signs 76 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a3986094a054706276918491809187414031a4907190a970b1956094a05484938193a0837062769154914391809150914091964190317190) = box27516_5_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 44 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a3986094a054706276918491809187414031a4907190a970b1956094a05484938193a0837062769154914391809150914091964190317190 box27516_5_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 12 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a970 box27516_5_gram12_run32_eq (box27516_5_gram12_run64_eq))

def box27516_5_gram12 : Tree 12 := .close 76 0x65215290219092606120521065b95297509792b696b56094657465b375a3b2a3a273ba537062b26196417341634192316021759021909270974092306120321073a8a39863946094a983706276918741964171902180a9708270216097406120a3986094a054706276918491809187414031a4907190a970b1956094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_5_gram12_checked : box27516_5_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram12_run (by decide +kernel)

def box27516_5_gram10 : Tree 12 := .split 0 0x0 1 9 (84824234734603) box27516_5_gram11 box27516_5_gram12
private theorem box27516_5_gram10_checked : box27516_5_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram10_run box27516_5_gram10_left_eq box27516_5_gram10_right_eq box27516_5_gram11_checked box27516_5_gram12_checked

def box27516_5_gram6 : Tree 12 := .split 6 0x609481937062769196419031 5 9 (-124411298331949) box27516_5_gram7 box27516_5_gram10
private theorem box27516_5_gram6_checked : box27516_5_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram6_run box27516_5_gram6_left_eq box27516_5_gram6_right_eq box27516_5_gram7_checked box27516_5_gram10_checked

def box27516_5_gram4 : Tree 12 := .split 1 0x65b9 1 9 (72854364494899) box27516_5_gram5 box27516_5_gram6
private theorem box27516_5_gram4_checked : box27516_5_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram4_run box27516_5_gram4_left_eq box27516_5_gram4_right_eq box27516_5_gram5_checked box27516_5_gram6_checked

def box27516_5_gram2 : Tree 12 := .split 4 0x7194609481939641 5 9 (-145105934838599) box27516_5_gram3 box27516_5_gram4
private theorem box27516_5_gram2_checked : box27516_5_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram2_run box27516_5_gram2_left_eq box27516_5_gram2_right_eq box27516_5_gram3_checked box27516_5_gram4_checked

private def box27516_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram1_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_5_gram13_run0 : Option (Grid 12) := box27516_5_gram13_run0Rows.map Grid.ofRows
private theorem box27516_5_gram13_run0_eq : (box27516_5_gram1_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_5_gram13_run0 := by decide +kernel

private theorem box27516_5_gram13_run : box27516_5_gram1_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_5_gram13_run0 :=
  box27516_5_gram13_run0_eq

private def box27516_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram13_run0 0 0 1 9 (120733845453715) false).map Grid.toRows)
private def box27516_5_gram13_left : Option (Grid 12) := box27516_5_gram13_leftRows.map Grid.ofRows
private theorem box27516_5_gram13_left_eq : splitChild? row27516Orientation.signs box27516_5_gram13_run0 0 0 1 9 (120733845453715) false = box27516_5_gram13_left := by decide +kernel

private def box27516_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram13_run0 0 0 1 9 (120733845453715) true).map Grid.toRows)
private def box27516_5_gram13_right : Option (Grid 12) := box27516_5_gram13_rightRows.map Grid.ofRows
private theorem box27516_5_gram13_right_eq : splitChild? row27516Orientation.signs box27516_5_gram13_run0 0 0 1 9 (120733845453715) true = box27516_5_gram13_right := by decide +kernel

private def box27516_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram13_left.bind (run row27516Orientation.signs 5 0x21606094403143919031))).map Grid.toRows)
private def box27516_5_gram14_run0 : Option (Grid 12) := box27516_5_gram14_run0Rows.map Grid.ofRows
private theorem box27516_5_gram14_run0_eq : (box27516_5_gram13_left.bind (run row27516Orientation.signs 5 0x21606094403143919031)) = box27516_5_gram14_run0 := by decide +kernel

private theorem box27516_5_gram14_run : box27516_5_gram13_left.bind (run row27516Orientation.signs 5 0x21606094403143919031) = box27516_5_gram14_run0 :=
  box27516_5_gram14_run0_eq

private def box27516_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram14_run0 0 0 5 9 (-121971531815780) false).map Grid.toRows)
private def box27516_5_gram14_left : Option (Grid 12) := box27516_5_gram14_leftRows.map Grid.ofRows
private theorem box27516_5_gram14_left_eq : splitChild? row27516Orientation.signs box27516_5_gram14_run0 0 0 5 9 (-121971531815780) false = box27516_5_gram14_left := by decide +kernel

private def box27516_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram14_run0 0 0 5 9 (-121971531815780) true).map Grid.toRows)
private def box27516_5_gram14_right : Option (Grid 12) := box27516_5_gram14_rightRows.map Grid.ofRows
private theorem box27516_5_gram14_right_eq : splitChild? row27516Orientation.signs box27516_5_gram14_run0 0 0 5 9 (-121971531815780) true = box27516_5_gram14_right := by decide +kernel

private def box27516_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram15_run0 : Option (Grid 12) := box27516_5_gram15_run0Rows.map Grid.ofRows
private theorem box27516_5_gram15_run0_eq : (box27516_5_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram15_run0 := by decide +kernel

private theorem box27516_5_gram15_run : box27516_5_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram15_run0 :=
  box27516_5_gram15_run0_eq

def box27516_5_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram15_checked : box27516_5_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram15_run (by decide +kernel)

private def box27516_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195))).map Grid.toRows)
private def box27516_5_gram16_run0 : Option (Grid 12) := box27516_5_gram16_run0Rows.map Grid.ofRows
private theorem box27516_5_gram16_run0_eq : (box27516_5_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195)) = box27516_5_gram16_run0 := by decide +kernel

private theorem box27516_5_gram16_run : box27516_5_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195) = box27516_5_gram16_run0 :=
  box27516_5_gram16_run0_eq

private def box27516_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram16_run0 0 0 1 9 (108763975214011) false).map Grid.toRows)
private def box27516_5_gram16_left : Option (Grid 12) := box27516_5_gram16_leftRows.map Grid.ofRows
private theorem box27516_5_gram16_left_eq : splitChild? row27516Orientation.signs box27516_5_gram16_run0 0 0 1 9 (108763975214011) false = box27516_5_gram16_left := by decide +kernel

private def box27516_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram16_run0 0 0 1 9 (108763975214011) true).map Grid.toRows)
private def box27516_5_gram16_right : Option (Grid 12) := box27516_5_gram16_rightRows.map Grid.ofRows
private theorem box27516_5_gram16_right_eq : splitChild? row27516Orientation.signs box27516_5_gram16_run0 0 0 1 9 (108763975214011) true = box27516_5_gram16_right := by decide +kernel

private def box27516_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram16_left.bind (run row27516Orientation.signs 32 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b7409740874082303210b89560947062b8917691859184918091b4315431403171902160b210b0957194609484938193706276915491439150914091964190317190))).map Grid.toRows)
private def box27516_5_gram17_run0 : Option (Grid 12) := box27516_5_gram17_run0Rows.map Grid.ofRows
private theorem box27516_5_gram17_run0_eq : (box27516_5_gram16_left.bind (run row27516Orientation.signs 32 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b7409740874082303210b89560947062b8917691859184918091b4315431403171902160b210b0957194609484938193706276915491439150914091964190317190)) = box27516_5_gram17_run0 := by decide +kernel

private def box27516_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram17_run0.bind (run row27516Orientation.signs 32 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b740))).map Grid.toRows)
private def box27516_5_gram17_run32 : Option (Grid 12) := box27516_5_gram17_run32Rows.map Grid.ofRows
private theorem box27516_5_gram17_run32_eq : (box27516_5_gram17_run0.bind (run row27516Orientation.signs 32 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b740)) = box27516_5_gram17_run32 := by decide +kernel

private def box27516_5_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram17_run32.bind (run row27516Orientation.signs 24 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210))).map Grid.toRows)
private def box27516_5_gram17_run64 : Option (Grid 12) := box27516_5_gram17_run64Rows.map Grid.ofRows
private theorem box27516_5_gram17_run64_eq : (box27516_5_gram17_run32.bind (run row27516Orientation.signs 24 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210)) = box27516_5_gram17_run64 := by decide +kernel

private theorem box27516_5_gram17_run : box27516_5_gram16_left.bind (run row27516Orientation.signs 88 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b7409740874082303210b89560947062b8917691859184918091b4315431403171902160b210b0957194609484938193706276915491439150914091964190317190) = box27516_5_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 56 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b7409740874082303210b89560947062b8917691859184918091b4315431403171902160b210b0957194609484938193706276915491439150914091964190317190 box27516_5_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 24 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b740 box27516_5_gram17_run32_eq (box27516_5_gram17_run64_eq))

def box27516_5_gram17 : Tree 12 := .close 88 0xb2612190924042306120b2103210b09792b642b632b6b7956394609496726372b76270627691b261923171902190b210321075a873a8b097b79592746174b764b753706276918741734192317190218082709740754092308230321075a842b670627691b4818741719021808270b7409740874082303210b89560947062b8917691859184918091b4315431403171902160b210b0957194609484938193706276915491439150914091964190317190
private theorem box27516_5_gram17_checked : box27516_5_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram17_run (by decide +kernel)

private def box27516_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram18_run0 : Option (Grid 12) := box27516_5_gram18_run0Rows.map Grid.ofRows
private theorem box27516_5_gram18_run0_eq : (box27516_5_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram18_run0 := by decide +kernel

private theorem box27516_5_gram18_run : box27516_5_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram18_run0 :=
  box27516_5_gram18_run0_eq

def box27516_5_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram18_checked : box27516_5_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram18_run (by decide +kernel)

def box27516_5_gram16 : Tree 12 := .split 2 0xb031b195 1 9 (108763975214011) box27516_5_gram17 box27516_5_gram18
private theorem box27516_5_gram16_checked : box27516_5_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram16_run box27516_5_gram16_left_eq box27516_5_gram16_right_eq box27516_5_gram17_checked box27516_5_gram18_checked

def box27516_5_gram14 : Tree 12 := .split 5 0x21606094403143919031 5 9 (-121971531815780) box27516_5_gram15 box27516_5_gram16
private theorem box27516_5_gram14_checked : box27516_5_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram14_run box27516_5_gram14_left_eq box27516_5_gram14_right_eq box27516_5_gram15_checked box27516_5_gram16_checked

private def box27516_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram19_run0 : Option (Grid 12) := box27516_5_gram19_run0Rows.map Grid.ofRows
private theorem box27516_5_gram19_run0_eq : (box27516_5_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram19_run0 := by decide +kernel

private theorem box27516_5_gram19_run : box27516_5_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram19_run0 :=
  box27516_5_gram19_run0_eq

def box27516_5_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram19_checked : box27516_5_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram19_run (by decide +kernel)

def box27516_5_gram13 : Tree 12 := .split 1 0x96b1 1 9 (120733845453715) box27516_5_gram14 box27516_5_gram19
private theorem box27516_5_gram13_checked : box27516_5_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram13_run box27516_5_gram13_left_eq box27516_5_gram13_right_eq box27516_5_gram14_checked box27516_5_gram19_checked

def box27516_5_gram1 : Tree 12 := .split 0 0x0 1 9 (96794104974307) box27516_5_gram2 box27516_5_gram13
theorem box27516_5_gram1_checked : box27516_5_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram1_run box27516_5_gram1_left_eq box27516_5_gram1_right_eq box27516_5_gram2_checked box27516_5_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
