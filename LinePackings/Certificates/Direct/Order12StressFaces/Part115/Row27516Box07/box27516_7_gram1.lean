module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

/-! # Gram checks for row 27516 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_7_gram1_run : box27516_7_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram0_left

private def box27516_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram0_left 0 0 1 9 (97238023776105) false).map Grid.toRows)
private def box27516_7_gram1_left : Option (Grid 12) := box27516_7_gram1_leftRows.map Grid.ofRows
private theorem box27516_7_gram1_left_eq : splitChild? row27516Orientation.signs box27516_7_gram0_left 0 0 1 9 (97238023776105) false = box27516_7_gram1_left := by decide +kernel

private def box27516_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram0_left 0 0 1 9 (97238023776105) true).map Grid.toRows)
private def box27516_7_gram1_right : Option (Grid 12) := box27516_7_gram1_rightRows.map Grid.ofRows
private theorem box27516_7_gram1_right_eq : splitChild? row27516Orientation.signs box27516_7_gram0_left 0 0 1 9 (97238023776105) true = box27516_7_gram1_right := by decide +kernel

private def box27516_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram1_left.bind (run row27516Orientation.signs 2 0x60949641))).map Grid.toRows)
private def box27516_7_gram2_run0 : Option (Grid 12) := box27516_7_gram2_run0Rows.map Grid.ofRows
private theorem box27516_7_gram2_run0_eq : (box27516_7_gram1_left.bind (run row27516Orientation.signs 2 0x60949641)) = box27516_7_gram2_run0 := by decide +kernel

private theorem box27516_7_gram2_run : box27516_7_gram1_left.bind (run row27516Orientation.signs 2 0x60949641) = box27516_7_gram2_run0 :=
  box27516_7_gram2_run0_eq

private def box27516_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram2_run0 0 0 5 9 (-144404158798638) false).map Grid.toRows)
private def box27516_7_gram2_left : Option (Grid 12) := box27516_7_gram2_leftRows.map Grid.ofRows
private theorem box27516_7_gram2_left_eq : splitChild? row27516Orientation.signs box27516_7_gram2_run0 0 0 5 9 (-144404158798638) false = box27516_7_gram2_left := by decide +kernel

private def box27516_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram2_run0 0 0 5 9 (-144404158798638) true).map Grid.toRows)
private def box27516_7_gram2_right : Option (Grid 12) := box27516_7_gram2_rightRows.map Grid.ofRows
private theorem box27516_7_gram2_right_eq : splitChild? row27516Orientation.signs box27516_7_gram2_run0 0 0 5 9 (-144404158798638) true = box27516_7_gram2_right := by decide +kernel

private def box27516_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram2_left.bind (run row27516Orientation.signs 32 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3a4938193a983a083706254918091a051903176409510a398a198a6b591a5ba95a1956394609491848493a983504140319510a39843959654a953549150415490))).map Grid.toRows)
private def box27516_7_gram3_run0 : Option (Grid 12) := box27516_7_gram3_run0Rows.map Grid.ofRows
private theorem box27516_7_gram3_run0_eq : (box27516_7_gram2_left.bind (run row27516Orientation.signs 32 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3a4938193a983a083706254918091a051903176409510a398a198a6b591a5ba95a1956394609491848493a983504140319510a39843959654a953549150415490)) = box27516_7_gram3_run0 := by decide +kernel

private def box27516_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram3_run0.bind (run row27516Orientation.signs 32 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3))).map Grid.toRows)
private def box27516_7_gram3_run32 : Option (Grid 12) := box27516_7_gram3_run32Rows.map Grid.ofRows
private theorem box27516_7_gram3_run32_eq : (box27516_7_gram3_run0.bind (run row27516Orientation.signs 32 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3)) = box27516_7_gram3_run32 := by decide +kernel

private def box27516_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram3_run32.bind (run row27516Orientation.signs 19 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574))).map Grid.toRows)
private def box27516_7_gram3_run64 : Option (Grid 12) := box27516_7_gram3_run64Rows.map Grid.ofRows
private theorem box27516_7_gram3_run64_eq : (box27516_7_gram3_run32.bind (run row27516Orientation.signs 19 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574)) = box27516_7_gram3_run64 := by decide +kernel

private theorem box27516_7_gram3_run : box27516_7_gram2_left.bind (run row27516Orientation.signs 83 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3a4938193a983a083706254918091a051903176409510a398a198a6b591a5ba95a1956394609491848493a983504140319510a39843959654a953549150415490) = box27516_7_gram3_run64 :=
  run_from_eq row27516Orientation.signs 32 51 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3a4938193a983a083706254918091a051903176409510a398a198a6b591a5ba95a1956394609491848493a983504140319510a39843959654a953549150415490 box27516_7_gram3_run0_eq (run_from_eq row27516Orientation.signs 32 19 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3 box27516_7_gram3_run32_eq (box27516_7_gram3_run64_eq))

def box27516_7_gram3 : Tree 12 := .close 83 0xa6b3a6736352536152616341216061205210321065b9a39863a760a7a09796b5ba95a6746574a07476547354a6b375a3a493a983a0839083706254918091a05196417341804150417190a47021607640714061209510a398a19891a5ba9560947564965465b3a4938193a983a083706254918091a051903176409510a398a198a6b591a5ba95a1956394609491848493a983504140319510a39843959654a953549150415490
private theorem box27516_7_gram3_checked : box27516_7_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram3_run (by decide +kernel)

private theorem box27516_7_gram4_run : box27516_7_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram2_right

private def box27516_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram2_right 0 0 1 9 (73977013336126) false).map Grid.toRows)
private def box27516_7_gram4_left : Option (Grid 12) := box27516_7_gram4_leftRows.map Grid.ofRows
private theorem box27516_7_gram4_left_eq : splitChild? row27516Orientation.signs box27516_7_gram2_right 0 0 1 9 (73977013336126) false = box27516_7_gram4_left := by decide +kernel

private def box27516_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram2_right 0 0 1 9 (73977013336126) true).map Grid.toRows)
private def box27516_7_gram4_right : Option (Grid 12) := box27516_7_gram4_rightRows.map Grid.ofRows
private theorem box27516_7_gram4_right_eq : splitChild? row27516Orientation.signs box27516_7_gram2_right 0 0 1 9 (73977013336126) true = box27516_7_gram4_right := by decide +kernel

private def box27516_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram4_left.bind (run row27516Orientation.signs 32 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b7637563706276914391856192618261874196418641403171902190927082709740734092306120321073a863946094918465b38493706286917691439187419641403171902160612086106394819471946094918484937062769143918091409196419041))).map Grid.toRows)
private def box27516_7_gram5_run0 : Option (Grid 12) := box27516_7_gram5_run0Rows.map Grid.ofRows
private theorem box27516_7_gram5_run0_eq : (box27516_7_gram4_left.bind (run row27516Orientation.signs 32 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b7637563706276914391856192618261874196418641403171902190927082709740734092306120321073a863946094918465b38493706286917691439187419641403171902160612086106394819471946094918484937062769143918091409196419041)) = box27516_7_gram5_run0 := by decide +kernel

private def box27516_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram5_run0.bind (run row27516Orientation.signs 32 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b763756370627691439185619261826187419641864140317190219092708270974073409230))).map Grid.toRows)
private def box27516_7_gram5_run32 : Option (Grid 12) := box27516_7_gram5_run32Rows.map Grid.ofRows
private theorem box27516_7_gram5_run32_eq : (box27516_7_gram5_run0.bind (run row27516Orientation.signs 32 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b763756370627691439185619261826187419641864140317190219092708270974073409230)) = box27516_7_gram5_run32 := by decide +kernel

private def box27516_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram5_run32.bind (run row27516Orientation.signs 26 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621))).map Grid.toRows)
private def box27516_7_gram5_run64 : Option (Grid 12) := box27516_7_gram5_run64Rows.map Grid.ofRows
private theorem box27516_7_gram5_run64_eq : (box27516_7_gram5_run32.bind (run row27516Orientation.signs 26 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621)) = box27516_7_gram5_run64 := by decide +kernel

private theorem box27516_7_gram5_run : box27516_7_gram4_left.bind (run row27516Orientation.signs 90 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b7637563706276914391856192618261874196418641403171902190927082709740734092306120321073a863946094918465b38493706286917691439187419641403171902160612086106394819471946094918484937062769143918091409196419041) = box27516_7_gram5_run64 :=
  run_from_eq row27516Orientation.signs 32 58 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b7637563706276914391856192618261874196418641403171902190927082709740734092306120321073a863946094918465b38493706286917691439187419641403171902160612086106394819471946094918484937062769143918091409196419041 box27516_7_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 26 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b763756370627691439185619261826187419641864140317190219092708270974073409230 box27516_7_gram5_run32_eq (box27516_7_gram5_run64_eq))

def box27516_7_gram5 : Tree 12 := .close 90 0xb763b75376535372735253615261632121306120321075a873a885a7609475b365b3b763b7538561536132618741964173418621632171902190974092306120321075a873a885a7609465b38493b7637563706276914391856192618261874196418641403171902190927082709740734092306120321073a863946094918465b38493706286917691439187419641403171902160612086106394819471946094918484937062769143918091409196419041
private theorem box27516_7_gram5_checked : box27516_7_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram5_run (by decide +kernel)

private def box27516_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190609481937062769196419031))).map Grid.toRows)
private def box27516_7_gram6_run0 : Option (Grid 12) := box27516_7_gram6_run0Rows.map Grid.ofRows
private theorem box27516_7_gram6_run0_eq : (box27516_7_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190609481937062769196419031)) = box27516_7_gram6_run0 := by decide +kernel

private theorem box27516_7_gram6_run : box27516_7_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190609481937062769196419031) = box27516_7_gram6_run0 :=
  box27516_7_gram6_run0_eq

private def box27516_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram6_run0 0 0 5 9 (-124250038897823) false).map Grid.toRows)
private def box27516_7_gram6_left : Option (Grid 12) := box27516_7_gram6_leftRows.map Grid.ofRows
private theorem box27516_7_gram6_left_eq : splitChild? row27516Orientation.signs box27516_7_gram6_run0 0 0 5 9 (-124250038897823) false = box27516_7_gram6_left := by decide +kernel

private def box27516_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram6_run0 0 0 5 9 (-124250038897823) true).map Grid.toRows)
private def box27516_7_gram6_right : Option (Grid 12) := box27516_7_gram6_rightRows.map Grid.ofRows
private theorem box27516_7_gram6_right_eq : splitChild? row27516Orientation.signs box27516_7_gram6_run0 0 0 5 9 (-124250038897823) true = box27516_7_gram6_right := by decide +kernel

private def box27516_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram6_left.bind (run row27516Orientation.signs 14 0x706276917190a398a9837062a398b895b195609496548593a9535491))).map Grid.toRows)
private def box27516_7_gram7_run0 : Option (Grid 12) := box27516_7_gram7_run0Rows.map Grid.ofRows
private theorem box27516_7_gram7_run0_eq : (box27516_7_gram6_left.bind (run row27516Orientation.signs 14 0x706276917190a398a9837062a398b895b195609496548593a9535491)) = box27516_7_gram7_run0 := by decide +kernel

private theorem box27516_7_gram7_run : box27516_7_gram6_left.bind (run row27516Orientation.signs 14 0x706276917190a398a9837062a398b895b195609496548593a9535491) = box27516_7_gram7_run0 :=
  box27516_7_gram7_run0_eq

private def box27516_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram7_run0 0 0 1 9 (85607518556115) false).map Grid.toRows)
private def box27516_7_gram7_left : Option (Grid 12) := box27516_7_gram7_leftRows.map Grid.ofRows
private theorem box27516_7_gram7_left_eq : splitChild? row27516Orientation.signs box27516_7_gram7_run0 0 0 1 9 (85607518556115) false = box27516_7_gram7_left := by decide +kernel

private def box27516_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram7_run0 0 0 1 9 (85607518556115) true).map Grid.toRows)
private def box27516_7_gram7_right : Option (Grid 12) := box27516_7_gram7_rightRows.map Grid.ofRows
private theorem box27516_7_gram7_right_eq : splitChild? row27516Orientation.signs box27516_7_gram7_run0 0 0 1 9 (85607518556115) true = box27516_7_gram7_right := by decide +kernel

private def box27516_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram7_left.bind (run row27516Orientation.signs 32 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398ba9563946094b764a98370627691b4818741964140317190a97065b9a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190))).map Grid.toRows)
private def box27516_7_gram8_run0 : Option (Grid 12) := box27516_7_gram8_run0Rows.map Grid.ofRows
private theorem box27516_7_gram8_run0_eq : (box27516_7_gram7_left.bind (run row27516Orientation.signs 32 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398ba9563946094b764a98370627691b4818741964140317190a97065b9a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190)) = box27516_7_gram8_run0 := by decide +kernel

private def box27516_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram8_run0.bind (run row27516Orientation.signs 19 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398))).map Grid.toRows)
private def box27516_7_gram8_run32 : Option (Grid 12) := box27516_7_gram8_run32Rows.map Grid.ofRows
private theorem box27516_7_gram8_run32_eq : (box27516_7_gram8_run0.bind (run row27516Orientation.signs 19 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398)) = box27516_7_gram8_run32 := by decide +kernel

private theorem box27516_7_gram8_run : box27516_7_gram7_left.bind (run row27516Orientation.signs 51 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398ba9563946094b764a98370627691b4818741964140317190a97065b9a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190) = box27516_7_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 19 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398ba9563946094b764a98370627691b4818741964140317190a97065b9a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190 box27516_7_gram8_run0_eq (box27516_7_gram8_run32_eq)

def box27516_7_gram8 : Tree 12 := .close 51 0xb3a7b79696b5ba95657476b365b3b7a375a3a983ba73b7639641734171909740612073a8a398ba9563946094b764a98370627691b4818741964140317190a97065b9a3b8ba9560946174a0548193a983a0837062b89176915491439180915091964190317190
private theorem box27516_7_gram8_checked : box27516_7_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram8_run (by decide +kernel)

private def box27516_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram9_run0 : Option (Grid 12) := box27516_7_gram9_run0Rows.map Grid.ofRows
private theorem box27516_7_gram9_run0_eq : (box27516_7_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram9_run0 := by decide +kernel

private theorem box27516_7_gram9_run : box27516_7_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram9_run0 :=
  box27516_7_gram9_run0_eq

def box27516_7_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram9_checked : box27516_7_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram9_run (by decide +kernel)

def box27516_7_gram7 : Tree 12 := .split 14 0x706276917190a398a9837062a398b895b195609496548593a9535491 1 9 (85607518556115) box27516_7_gram8 box27516_7_gram9
private theorem box27516_7_gram7_checked : box27516_7_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram7_run box27516_7_gram7_left_eq box27516_7_gram7_right_eq box27516_7_gram8_checked box27516_7_gram9_checked

private theorem box27516_7_gram10_run : box27516_7_gram6_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram6_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram6_right

private def box27516_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram6_right 0 0 1 9 (85607518556115) false).map Grid.toRows)
private def box27516_7_gram10_left : Option (Grid 12) := box27516_7_gram10_leftRows.map Grid.ofRows
private theorem box27516_7_gram10_left_eq : splitChild? row27516Orientation.signs box27516_7_gram6_right 0 0 1 9 (85607518556115) false = box27516_7_gram10_left := by decide +kernel

private def box27516_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram6_right 0 0 1 9 (85607518556115) true).map Grid.toRows)
private def box27516_7_gram10_right : Option (Grid 12) := box27516_7_gram10_rightRows.map Grid.ofRows
private theorem box27516_7_gram10_right_eq : splitChild? row27516Orientation.signs box27516_7_gram6_right 0 0 1 9 (85607518556115) true = box27516_7_gram10_right := by decide +kernel

private def box27516_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram10_left.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970927097409230321060946174a05470627691849196414031a490719021606120861071946094a0548193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_7_gram11_run0 : Option (Grid 12) := box27516_7_gram11_run0Rows.map Grid.ofRows
private theorem box27516_7_gram11_run0_eq : (box27516_7_gram10_left.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970927097409230321060946174a05470627691849196414031a490719021606120861071946094a0548193a0837062769154914391809150914091964190317190)) = box27516_7_gram11_run0 := by decide +kernel

private def box27516_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram11_run0.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970))).map Grid.toRows)
private def box27516_7_gram11_run32 : Option (Grid 12) := box27516_7_gram11_run32Rows.map Grid.ofRows
private theorem box27516_7_gram11_run32_eq : (box27516_7_gram11_run0.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970)) = box27516_7_gram11_run32 := by decide +kernel

private def box27516_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram11_run32.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a3986394))).map Grid.toRows)
private def box27516_7_gram11_run64 : Option (Grid 12) := box27516_7_gram11_run64Rows.map Grid.ofRows
private theorem box27516_7_gram11_run64_eq : (box27516_7_gram11_run32.bind (run row27516Orientation.signs 32 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a3986394)) = box27516_7_gram11_run64 := by decide +kernel

private def box27516_7_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram11_run64.bind (run row27516Orientation.signs 7 0xb9a5ba7575b3b7a375a3a983ba73))).map Grid.toRows)
private def box27516_7_gram11_run96 : Option (Grid 12) := box27516_7_gram11_run96Rows.map Grid.ofRows
private theorem box27516_7_gram11_run96_eq : (box27516_7_gram11_run64.bind (run row27516Orientation.signs 7 0xb9a5ba7575b3b7a375a3a983ba73)) = box27516_7_gram11_run96 := by decide +kernel

private theorem box27516_7_gram11_run : box27516_7_gram10_left.bind (run row27516Orientation.signs 103 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970927097409230321060946174a05470627691849196414031a490719021606120861071946094a0548193a0837062769154914391809150914091964190317190) = box27516_7_gram11_run96 :=
  run_from_eq row27516Orientation.signs 32 71 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970927097409230321060946174a05470627691849196414031a490719021606120861071946094a0548193a0837062769154914391809150914091964190317190 box27516_7_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 39 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970 box27516_7_gram11_run32_eq (run_from_eq row27516Orientation.signs 32 7 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a3986394 box27516_7_gram11_run64_eq (box27516_7_gram11_run96_eq)))

def box27516_7_gram11 : Tree 12 := .close 103 0xb9a5ba7575b3b7a375a3a983ba73b763ba53b762b261734163217190219097406120321073a8a398b165609465b3a98370627691926187419641923171902190a9709740923061203210a39863946094a983a073706276919281826196418641734171902190a97092708270974092306120321073a8a3986094a05470628691769187419641a49071902190a970927097409230321060946174a05470627691849196414031a490719021606120861071946094a0548193a0837062769154914391809150914091964190317190
private theorem box27516_7_gram11_checked : box27516_7_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram11_run (by decide +kernel)

private def box27516_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram10_right.bind (run row27516Orientation.signs 32 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054a983706276919641a4907190a97097406120a39860947062769140317190a970b1956094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_7_gram12_run0 : Option (Grid 12) := box27516_7_gram12_run0Rows.map Grid.ofRows
private theorem box27516_7_gram12_run0_eq : (box27516_7_gram10_right.bind (run row27516Orientation.signs 32 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054a983706276919641a4907190a97097406120a39860947062769140317190a970b1956094a05484938193a0837062769154914391809150914091964190317190)) = box27516_7_gram12_run0 := by decide +kernel

private def box27516_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram12_run0.bind (run row27516Orientation.signs 32 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054))).map Grid.toRows)
private def box27516_7_gram12_run32 : Option (Grid 12) := box27516_7_gram12_run32Rows.map Grid.ofRows
private theorem box27516_7_gram12_run32_eq : (box27516_7_gram12_run0.bind (run row27516Orientation.signs 32 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054)) = box27516_7_gram12_run32 := by decide +kernel

private def box27516_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram12_run32.bind (run row27516Orientation.signs 7 0x96b5657475b365b3b7a375a354a3))).map Grid.toRows)
private def box27516_7_gram12_run64 : Option (Grid 12) := box27516_7_gram12_run64Rows.map Grid.ofRows
private theorem box27516_7_gram12_run64_eq : (box27516_7_gram12_run32.bind (run row27516Orientation.signs 7 0x96b5657475b365b3b7a375a354a3)) = box27516_7_gram12_run64 := by decide +kernel

private theorem box27516_7_gram12_run : box27516_7_gram10_right.bind (run row27516Orientation.signs 71 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054a983706276919641a4907190a97097406120a39860947062769140317190a970b1956094a05484938193a0837062769154914391809150914091964190317190) = box27516_7_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 39 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054a983706276919641a4907190a97097406120a39860947062769140317190a970b1956094a05484938193a0837062769154914391809150914091964190317190 box27516_7_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 7 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054 box27516_7_gram12_run32_eq (box27516_7_gram12_run64_eq))

def box27516_7_gram12 : Tree 12 := .close 71 0x96b5657475b365b3b7a375a354a3ba73b763b762b26196417341634171902190a470927092306120321073a8a398a09863946094a98370627691874196417190a970216097406120a3986094a054a983706276919641a4907190a97097406120a39860947062769140317190a970b1956094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_7_gram12_checked : box27516_7_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram12_run (by decide +kernel)

def box27516_7_gram10 : Tree 12 := .split 0 0x0 1 9 (85607518556115) box27516_7_gram11 box27516_7_gram12
private theorem box27516_7_gram10_checked : box27516_7_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram10_run box27516_7_gram10_left_eq box27516_7_gram10_right_eq box27516_7_gram11_checked box27516_7_gram12_checked

def box27516_7_gram6 : Tree 12 := .split 9 0x706276917190609481937062769196419031 5 9 (-124250038897823) box27516_7_gram7 box27516_7_gram10
private theorem box27516_7_gram6_checked : box27516_7_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram6_run box27516_7_gram6_left_eq box27516_7_gram6_right_eq box27516_7_gram7_checked box27516_7_gram10_checked

def box27516_7_gram4 : Tree 12 := .split 0 0x0 1 9 (73977013336126) box27516_7_gram5 box27516_7_gram6
private theorem box27516_7_gram4_checked : box27516_7_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram4_run box27516_7_gram4_left_eq box27516_7_gram4_right_eq box27516_7_gram5_checked box27516_7_gram6_checked

def box27516_7_gram2 : Tree 12 := .split 2 0x60949641 5 9 (-144404158798638) box27516_7_gram3 box27516_7_gram4
private theorem box27516_7_gram2_checked : box27516_7_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram2_run box27516_7_gram2_left_eq box27516_7_gram2_right_eq box27516_7_gram3_checked box27516_7_gram4_checked

private def box27516_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram1_right.bind (run row27516Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27516_7_gram13_run0 : Option (Grid 12) := box27516_7_gram13_run0Rows.map Grid.ofRows
private theorem box27516_7_gram13_run0_eq : (box27516_7_gram1_right.bind (run row27516Orientation.signs 1 0xb093)) = box27516_7_gram13_run0 := by decide +kernel

private theorem box27516_7_gram13_run : box27516_7_gram1_right.bind (run row27516Orientation.signs 1 0xb093) = box27516_7_gram13_run0 :=
  box27516_7_gram13_run0_eq

private def box27516_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram13_run0 0 0 1 9 (120499034216083) false).map Grid.toRows)
private def box27516_7_gram13_left : Option (Grid 12) := box27516_7_gram13_leftRows.map Grid.ofRows
private theorem box27516_7_gram13_left_eq : splitChild? row27516Orientation.signs box27516_7_gram13_run0 0 0 1 9 (120499034216083) false = box27516_7_gram13_left := by decide +kernel

private def box27516_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram13_run0 0 0 1 9 (120499034216083) true).map Grid.toRows)
private def box27516_7_gram13_right : Option (Grid 12) := box27516_7_gram13_rightRows.map Grid.ofRows
private theorem box27516_7_gram13_right_eq : splitChild? row27516Orientation.signs box27516_7_gram13_run0 0 0 1 9 (120499034216083) true = box27516_7_gram13_right := by decide +kernel

private def box27516_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram13_left.bind (run row27516Orientation.signs 11 0x70627691609440312160719496548193549143919031))).map Grid.toRows)
private def box27516_7_gram14_run0 : Option (Grid 12) := box27516_7_gram14_run0Rows.map Grid.ofRows
private theorem box27516_7_gram14_run0_eq : (box27516_7_gram13_left.bind (run row27516Orientation.signs 11 0x70627691609440312160719496548193549143919031)) = box27516_7_gram14_run0 := by decide +kernel

private theorem box27516_7_gram14_run : box27516_7_gram13_left.bind (run row27516Orientation.signs 11 0x70627691609440312160719496548193549143919031) = box27516_7_gram14_run0 :=
  box27516_7_gram14_run0_eq

private def box27516_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram14_run0 0 0 5 9 (-121227420884644) false).map Grid.toRows)
private def box27516_7_gram14_left : Option (Grid 12) := box27516_7_gram14_leftRows.map Grid.ofRows
private theorem box27516_7_gram14_left_eq : splitChild? row27516Orientation.signs box27516_7_gram14_run0 0 0 5 9 (-121227420884644) false = box27516_7_gram14_left := by decide +kernel

private def box27516_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram14_run0 0 0 5 9 (-121227420884644) true).map Grid.toRows)
private def box27516_7_gram14_right : Option (Grid 12) := box27516_7_gram14_rightRows.map Grid.ofRows
private theorem box27516_7_gram14_right_eq : splitChild? row27516Orientation.signs box27516_7_gram14_run0 0 0 5 9 (-121227420884644) true = box27516_7_gram14_right := by decide +kernel

private def box27516_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram15_run0 : Option (Grid 12) := box27516_7_gram15_run0Rows.map Grid.ofRows
private theorem box27516_7_gram15_run0_eq : (box27516_7_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram15_run0 := by decide +kernel

private theorem box27516_7_gram15_run : box27516_7_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram15_run0 :=
  box27516_7_gram15_run0_eq

def box27516_7_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram15_checked : box27516_7_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram15_run (by decide +kernel)

private def box27516_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195))).map Grid.toRows)
private def box27516_7_gram16_run0 : Option (Grid 12) := box27516_7_gram16_run0Rows.map Grid.ofRows
private theorem box27516_7_gram16_run0_eq : (box27516_7_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195)) = box27516_7_gram16_run0 := by decide +kernel

private theorem box27516_7_gram16_run : box27516_7_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195) = box27516_7_gram16_run0 :=
  box27516_7_gram16_run0_eq

private def box27516_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram16_run0 0 0 1 9 (108868528996094) false).map Grid.toRows)
private def box27516_7_gram16_left : Option (Grid 12) := box27516_7_gram16_leftRows.map Grid.ofRows
private theorem box27516_7_gram16_left_eq : splitChild? row27516Orientation.signs box27516_7_gram16_run0 0 0 1 9 (108868528996094) false = box27516_7_gram16_left := by decide +kernel

private def box27516_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram16_run0 0 0 1 9 (108868528996094) true).map Grid.toRows)
private def box27516_7_gram16_right : Option (Grid 12) := box27516_7_gram16_rightRows.map Grid.ofRows
private theorem box27516_7_gram16_right_eq : splitChild? row27516Orientation.signs box27516_7_gram16_run0 0 0 1 9 (108868528996094) true = box27516_7_gram16_right := by decide +kernel

private def box27516_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram16_left.bind (run row27516Orientation.signs 32 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b740974087408230321042b66094965470627691859184918091b4815431403171902160b210b895b0956094965484938193a0837062b891769185915491439180915091409190317190))).map Grid.toRows)
private def box27516_7_gram17_run0 : Option (Grid 12) := box27516_7_gram17_run0Rows.map Grid.ofRows
private theorem box27516_7_gram17_run0_eq : (box27516_7_gram16_left.bind (run row27516Orientation.signs 32 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b740974087408230321042b66094965470627691859184918091b4815431403171902160b210b895b0956094965484938193a0837062b891769185915491439180915091409190317190)) = box27516_7_gram17_run0 := by decide +kernel

private def box27516_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram17_run0.bind (run row27516Orientation.signs 32 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b7409740874082303210))).map Grid.toRows)
private def box27516_7_gram17_run32 : Option (Grid 12) := box27516_7_gram17_run32Rows.map Grid.ofRows
private theorem box27516_7_gram17_run32_eq : (box27516_7_gram17_run0.bind (run row27516Orientation.signs 32 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b7409740874082303210)) = box27516_7_gram17_run32 := by decide +kernel

private def box27516_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram17_run32.bind (run row27516Orientation.signs 27 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6))).map Grid.toRows)
private def box27516_7_gram17_run64 : Option (Grid 12) := box27516_7_gram17_run64Rows.map Grid.ofRows
private theorem box27516_7_gram17_run64_eq : (box27516_7_gram17_run32.bind (run row27516Orientation.signs 27 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6)) = box27516_7_gram17_run64 := by decide +kernel

private theorem box27516_7_gram17_run : box27516_7_gram16_left.bind (run row27516Orientation.signs 91 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b740974087408230321042b66094965470627691859184918091b4815431403171902160b210b895b0956094965484938193a0837062b891769185915491439180915091409190317190) = box27516_7_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 59 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b740974087408230321042b66094965470627691859184918091b4815431403171902160b210b895b0956094965484938193a0837062b891769185915491439180915091409190317190 box27516_7_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 27 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b7409740874082303210 box27516_7_gram17_run32_eq (box27516_7_gram17_run64_eq))

def box27516_7_gram17 : Tree 12 := .close 91 0x73a8a3b7b397ba95b79575b3a983ba7373b2b792b762b261926187417341923196217190219097406120b210321075a8a398b09792b6b7956094b7539672b76270627691b26187417341923171902190a970974075409230321075a89274a054706276918741719021808270b740974087408230321042b66094965470627691859184918091b4815431403171902160b210b895b0956094965484938193a0837062b891769185915491439180915091409190317190
private theorem box27516_7_gram17_checked : box27516_7_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram17_run (by decide +kernel)

private def box27516_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram18_run0 : Option (Grid 12) := box27516_7_gram18_run0Rows.map Grid.ofRows
private theorem box27516_7_gram18_run0_eq : (box27516_7_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram18_run0 := by decide +kernel

private theorem box27516_7_gram18_run : box27516_7_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram18_run0 :=
  box27516_7_gram18_run0_eq

def box27516_7_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram18_checked : box27516_7_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram18_run (by decide +kernel)

def box27516_7_gram16 : Tree 12 := .split 2 0xb031b195 1 9 (108868528996094) box27516_7_gram17 box27516_7_gram18
private theorem box27516_7_gram16_checked : box27516_7_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram16_run box27516_7_gram16_left_eq box27516_7_gram16_right_eq box27516_7_gram17_checked box27516_7_gram18_checked

def box27516_7_gram14 : Tree 12 := .split 11 0x70627691609440312160719496548193549143919031 5 9 (-121227420884644) box27516_7_gram15 box27516_7_gram16
private theorem box27516_7_gram14_checked : box27516_7_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram14_run box27516_7_gram14_left_eq box27516_7_gram14_right_eq box27516_7_gram15_checked box27516_7_gram16_checked

private def box27516_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_7_gram19_run0 : Option (Grid 12) := box27516_7_gram19_run0Rows.map Grid.ofRows
private theorem box27516_7_gram19_run0_eq : (box27516_7_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_7_gram19_run0 := by decide +kernel

private theorem box27516_7_gram19_run : box27516_7_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_7_gram19_run0 :=
  box27516_7_gram19_run0_eq

def box27516_7_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_7_gram19_checked : box27516_7_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram19_run (by decide +kernel)

def box27516_7_gram13 : Tree 12 := .split 1 0xb093 1 9 (120499034216083) box27516_7_gram14 box27516_7_gram19
private theorem box27516_7_gram13_checked : box27516_7_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram13_run box27516_7_gram13_left_eq box27516_7_gram13_right_eq box27516_7_gram14_checked box27516_7_gram19_checked

def box27516_7_gram1 : Tree 12 := .split 0 0x0 1 9 (97238023776105) box27516_7_gram2 box27516_7_gram13
theorem box27516_7_gram1_checked : box27516_7_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram1_run box27516_7_gram1_left_eq box27516_7_gram1_right_eq box27516_7_gram2_checked box27516_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
