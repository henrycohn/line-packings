module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.Bounds

/-! # Gram checks for row 27516 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_1_gram1_run : box27516_1_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram0_left

private def box27516_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram0_left 0 0 1 9 (95821349413830) false).map Grid.toRows)
private def box27516_1_gram1_left : Option (Grid 12) := box27516_1_gram1_leftRows.map Grid.ofRows
private theorem box27516_1_gram1_left_eq : splitChild? row27516Orientation.signs box27516_1_gram0_left 0 0 1 9 (95821349413830) false = box27516_1_gram1_left := by decide +kernel

private def box27516_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram0_left 0 0 1 9 (95821349413830) true).map Grid.toRows)
private def box27516_1_gram1_right : Option (Grid 12) := box27516_1_gram1_rightRows.map Grid.ofRows
private theorem box27516_1_gram1_right_eq : splitChild? row27516Orientation.signs box27516_1_gram0_left 0 0 1 9 (95821349413830) true = box27516_1_gram1_right := by decide +kernel

private def box27516_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram1_left.bind (run row27516Orientation.signs 1 0x7691))).map Grid.toRows)
private def box27516_1_gram2_run0 : Option (Grid 12) := box27516_1_gram2_run0Rows.map Grid.ofRows
private theorem box27516_1_gram2_run0_eq : (box27516_1_gram1_left.bind (run row27516Orientation.signs 1 0x7691)) = box27516_1_gram2_run0 := by decide +kernel

private theorem box27516_1_gram2_run : box27516_1_gram1_left.bind (run row27516Orientation.signs 1 0x7691) = box27516_1_gram2_run0 :=
  box27516_1_gram2_run0_eq

private def box27516_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram2_run0 0 0 5 9 (-146576667241235) false).map Grid.toRows)
private def box27516_1_gram2_left : Option (Grid 12) := box27516_1_gram2_leftRows.map Grid.ofRows
private theorem box27516_1_gram2_left_eq : splitChild? row27516Orientation.signs box27516_1_gram2_run0 0 0 5 9 (-146576667241235) false = box27516_1_gram2_left := by decide +kernel

private def box27516_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram2_run0 0 0 5 9 (-146576667241235) true).map Grid.toRows)
private def box27516_1_gram2_right : Option (Grid 12) := box27516_1_gram2_rightRows.map Grid.ofRows
private theorem box27516_1_gram2_right_eq : splitChild? row27516Orientation.signs box27516_1_gram2_run0 0 0 5 9 (-146576667241235) true = box27516_1_gram2_right := by decide +kernel

private def box27516_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram2_left.bind (run row27516Orientation.signs 32 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a873a8a39865b38593a9838741734171909510a39885948193a9837062769154917190a3986394609491848493a98370624031a39843957594609496545493a953))).map Grid.toRows)
private def box27516_1_gram3_run0 : Option (Grid 12) := box27516_1_gram3_run0Rows.map Grid.ofRows
private theorem box27516_1_gram3_run0_eq : (box27516_1_gram2_left.bind (run row27516Orientation.signs 32 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a873a8a39865b38593a9838741734171909510a39885948193a9837062769154917190a3986394609491848493a98370624031a39843957594609496545493a953)) = box27516_1_gram3_run0 := by decide +kernel

private def box27516_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram3_run0.bind (run row27516Orientation.signs 20 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a8))).map Grid.toRows)
private def box27516_1_gram3_run32 : Option (Grid 12) := box27516_1_gram3_run32Rows.map Grid.ofRows
private theorem box27516_1_gram3_run32_eq : (box27516_1_gram3_run0.bind (run row27516Orientation.signs 20 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a8)) = box27516_1_gram3_run32 := by decide +kernel

private theorem box27516_1_gram3_run : box27516_1_gram2_left.bind (run row27516Orientation.signs 52 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a873a8a39865b38593a9838741734171909510a39885948193a9837062769154917190a3986394609491848493a98370624031a39843957594609496545493a953) = box27516_1_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 20 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a873a8a39865b38593a9838741734171909510a39885948193a9837062769154917190a3986394609491848493a98370624031a39843957594609496545493a953 box27516_1_gram3_run0_eq (box27516_1_gram3_run32_eq)

def box27516_1_gram3 : Tree 12 := .close 52 0x746575946594657497649654765475a365b954b995b6b49696b56574735475a37653735475a375a873a8a39865b38593a9838741734171909510a39885948193a9837062769154917190a3986394609491848493a98370624031a39843957594609496545493a953
private theorem box27516_1_gram3_checked : box27516_1_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram3_run (by decide +kernel)

private theorem box27516_1_gram4_run : box27516_1_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_1_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_1_gram2_right

private def box27516_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram2_right 0 0 1 9 (70576670871026) false).map Grid.toRows)
private def box27516_1_gram4_left : Option (Grid 12) := box27516_1_gram4_leftRows.map Grid.ofRows
private theorem box27516_1_gram4_left_eq : splitChild? row27516Orientation.signs box27516_1_gram2_right 0 0 1 9 (70576670871026) false = box27516_1_gram4_left := by decide +kernel

private def box27516_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram2_right 0 0 1 9 (70576670871026) true).map Grid.toRows)
private def box27516_1_gram4_right : Option (Grid 12) := box27516_1_gram4_rightRows.map Grid.ofRows
private theorem box27516_1_gram4_right_eq : splitChild? row27516Orientation.signs box27516_1_gram2_right 0 0 1 9 (70576670871026) true = box27516_1_gram4_right := by decide +kernel

private def box27516_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a57563856153618741734186217190219092708270217097408740762061206394609465b370628691769196416120639481947194609443918091409196419041))).map Grid.toRows)
private def box27516_1_gram5_run0 : Option (Grid 12) := box27516_1_gram5_run0Rows.map Grid.ofRows
private theorem box27516_1_gram5_run0_eq : (box27516_1_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a57563856153618741734186217190219092708270217097408740762061206394609465b370628691769196416120639481947194609443918091409196419041)) = box27516_1_gram5_run0 := by decide +kernel

private def box27516_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram5_run0.bind (run row27516Orientation.signs 3 0x75a885a787a5))).map Grid.toRows)
private def box27516_1_gram5_run32 : Option (Grid 12) := box27516_1_gram5_run32Rows.map Grid.ofRows
private theorem box27516_1_gram5_run32_eq : (box27516_1_gram5_run0.bind (run row27516Orientation.signs 3 0x75a885a787a5)) = box27516_1_gram5_run32 := by decide +kernel

private theorem box27516_1_gram5_run : box27516_1_gram4_left.bind (run row27516Orientation.signs 35 0x75a885a787a57563856153618741734186217190219092708270217097408740762061206394609465b370628691769196416120639481947194609443918091409196419041) = box27516_1_gram5_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x75a885a787a57563856153618741734186217190219092708270217097408740762061206394609465b370628691769196416120639481947194609443918091409196419041 box27516_1_gram5_run0_eq (box27516_1_gram5_run32_eq)

def box27516_1_gram5 : Tree 12 := .close 35 0x75a885a787a57563856153618741734186217190219092708270217097408740762061206394609465b370628691769196416120639481947194609443918091409196419041
private theorem box27516_1_gram5_checked : box27516_1_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram5_run (by decide +kernel)

private def box27516_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram4_right.bind (run row27516Orientation.signs 16 0x73a87062769187417190706276917190706260948193a0834391809196419031))).map Grid.toRows)
private def box27516_1_gram6_run0 : Option (Grid 12) := box27516_1_gram6_run0Rows.map Grid.ofRows
private theorem box27516_1_gram6_run0_eq : (box27516_1_gram4_right.bind (run row27516Orientation.signs 16 0x73a87062769187417190706276917190706260948193a0834391809196419031)) = box27516_1_gram6_run0 := by decide +kernel

private theorem box27516_1_gram6_run : box27516_1_gram4_right.bind (run row27516Orientation.signs 16 0x73a87062769187417190706276917190706260948193a0834391809196419031) = box27516_1_gram6_run0 :=
  box27516_1_gram6_run0_eq

private def box27516_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram6_run0 0 0 5 9 (-124819352739997) false).map Grid.toRows)
private def box27516_1_gram6_left : Option (Grid 12) := box27516_1_gram6_leftRows.map Grid.ofRows
private theorem box27516_1_gram6_left_eq : splitChild? row27516Orientation.signs box27516_1_gram6_run0 0 0 5 9 (-124819352739997) false = box27516_1_gram6_left := by decide +kernel

private def box27516_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram6_run0 0 0 5 9 (-124819352739997) true).map Grid.toRows)
private def box27516_1_gram6_right : Option (Grid 12) := box27516_1_gram6_rightRows.map Grid.ofRows
private theorem box27516_1_gram6_right_eq : splitChild? row27516Orientation.signs box27516_1_gram6_run0 0 0 5 9 (-124819352739997) true = box27516_1_gram6_right := by decide +kernel

private def box27516_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a970b195a054859354915091))).map Grid.toRows)
private def box27516_1_gram7_run0 : Option (Grid 12) := box27516_1_gram7_run0Rows.map Grid.ofRows
private theorem box27516_1_gram7_run0_eq : (box27516_1_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a970b195a054859354915091)) = box27516_1_gram7_run0 := by decide +kernel

private theorem box27516_1_gram7_run : box27516_1_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a970b195a054859354915091) = box27516_1_gram7_run0 :=
  box27516_1_gram7_run0_eq

private def box27516_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram7_run0 0 0 1 9 (83199010142428) false).map Grid.toRows)
private def box27516_1_gram7_left : Option (Grid 12) := box27516_1_gram7_leftRows.map Grid.ofRows
private theorem box27516_1_gram7_left_eq : splitChild? row27516Orientation.signs box27516_1_gram7_run0 0 0 1 9 (83199010142428) false = box27516_1_gram7_left := by decide +kernel

private def box27516_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram7_run0 0 0 1 9 (83199010142428) true).map Grid.toRows)
private def box27516_1_gram7_right : Option (Grid 12) := box27516_1_gram7_rightRows.map Grid.ofRows
private theorem box27516_1_gram7_right_eq : splitChild? row27516Orientation.signs box27516_1_gram7_run0 0 0 1 9 (83199010142428) true = box27516_1_gram7_right := by decide +kernel

private def box27516_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram7_left.bind (run row27516Orientation.signs 32 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190a9702160974061205210b7a873a8a398ba95b89563946094b7648193a983a083a073b45370627691859184915491439180915091409187419641734190317190))).map Grid.toRows)
private def box27516_1_gram8_run0 : Option (Grid 12) := box27516_1_gram8_run0Rows.map Grid.ofRows
private theorem box27516_1_gram8_run0_eq : (box27516_1_gram7_left.bind (run row27516Orientation.signs 32 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190a9702160974061205210b7a873a8a398ba95b89563946094b7648193a983a083a073b45370627691859184915491439180915091409187419641734190317190)) = box27516_1_gram8_run0 := by decide +kernel

private def box27516_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram8_run0.bind (run row27516Orientation.signs 32 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190))).map Grid.toRows)
private def box27516_1_gram8_run32 : Option (Grid 12) := box27516_1_gram8_run32Rows.map Grid.ofRows
private theorem box27516_1_gram8_run32_eq : (box27516_1_gram8_run0.bind (run row27516Orientation.signs 32 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190)) = box27516_1_gram8_run32 := by decide +kernel

private def box27516_1_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram8_run32.bind (run row27516Orientation.signs 3 0xa673a6536352))).map Grid.toRows)
private def box27516_1_gram8_run64 : Option (Grid 12) := box27516_1_gram8_run64Rows.map Grid.ofRows
private theorem box27516_1_gram8_run64_eq : (box27516_1_gram8_run32.bind (run row27516Orientation.signs 3 0xa673a6536352)) = box27516_1_gram8_run64 := by decide +kernel

private theorem box27516_1_gram8_run : box27516_1_gram7_left.bind (run row27516Orientation.signs 67 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190a9702160974061205210b7a873a8a398ba95b89563946094b7648193a983a083a073b45370627691859184915491439180915091409187419641734190317190) = box27516_1_gram8_run64 :=
  run_from_eq row27516Orientation.signs 32 35 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190a9702160974061205210b7a873a8a398ba95b89563946094b7648193a983a083a073b45370627691859184915491439180915091409187419641734190317190 box27516_1_gram8_run0_eq (run_from_eq row27516Orientation.signs 32 3 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190 box27516_1_gram8_run32_eq (box27516_1_gram8_run64_eq))

def box27516_1_gram8 : Tree 12 := .close 67 0xa673a65363525261a651a6412190a47092703270974092306120321073bab7a873a8a398a198a098ba956394609465b3a983ba73b7637062b891769187419641734140317190a9702160974061205210b7a873a8a398ba95b89563946094b7648193a983a083a073b45370627691859184915491439180915091409187419641734190317190
private theorem box27516_1_gram8_checked : box27516_1_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram8_run (by decide +kernel)

private def box27516_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_1_gram9_run0 : Option (Grid 12) := box27516_1_gram9_run0Rows.map Grid.ofRows
private theorem box27516_1_gram9_run0_eq : (box27516_1_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_1_gram9_run0 := by decide +kernel

private theorem box27516_1_gram9_run : box27516_1_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_1_gram9_run0 :=
  box27516_1_gram9_run0_eq

def box27516_1_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_1_gram9_checked : box27516_1_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram9_run (by decide +kernel)

def box27516_1_gram7 : Tree 12 := .split 11 0xa398a983a398a983a398a970b195a054859354915091 1 9 (83199010142428) box27516_1_gram8 box27516_1_gram9
private theorem box27516_1_gram7_checked : box27516_1_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram7_run box27516_1_gram7_left_eq box27516_1_gram7_right_eq box27516_1_gram8_checked box27516_1_gram9_checked

private def box27516_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram6_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_1_gram10_run0 : Option (Grid 12) := box27516_1_gram10_run0Rows.map Grid.ofRows
private theorem box27516_1_gram10_run0_eq : (box27516_1_gram6_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_1_gram10_run0 := by decide +kernel

private theorem box27516_1_gram10_run : box27516_1_gram6_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_1_gram10_run0 :=
  box27516_1_gram10_run0_eq

private def box27516_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram10_run0 0 0 1 9 (83199010142428) false).map Grid.toRows)
private def box27516_1_gram10_left : Option (Grid 12) := box27516_1_gram10_leftRows.map Grid.ofRows
private theorem box27516_1_gram10_left_eq : splitChild? row27516Orientation.signs box27516_1_gram10_run0 0 0 1 9 (83199010142428) false = box27516_1_gram10_left := by decide +kernel

private def box27516_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram10_run0 0 0 1 9 (83199010142428) true).map Grid.toRows)
private def box27516_1_gram10_right : Option (Grid 12) := box27516_1_gram10_rightRows.map Grid.ofRows
private theorem box27516_1_gram10_right_eq : splitChild? row27516Orientation.signs box27516_1_gram10_run0 0 0 1 9 (83199010142428) true = box27516_1_gram10_right := by decide +kernel

private def box27516_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram10_left.bind (run row27516Orientation.signs 32 0x975292615261923121909740923061205210321075a885a75097609465b3756370628561926187419641864173416341719021909270974092306120321075a873a86394609465b3706286917691874196414031719021606120861063946094819370627691849143914091964190317190))).map Grid.toRows)
private def box27516_1_gram11_run0 : Option (Grid 12) := box27516_1_gram11_run0Rows.map Grid.ofRows
private theorem box27516_1_gram11_run0_eq : (box27516_1_gram10_left.bind (run row27516Orientation.signs 32 0x975292615261923121909740923061205210321075a885a75097609465b3756370628561926187419641864173416341719021909270974092306120321075a873a86394609465b3706286917691874196414031719021606120861063946094819370627691849143914091964190317190)) = box27516_1_gram11_run0 := by decide +kernel

private def box27516_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram11_run0.bind (run row27516Orientation.signs 25 0x975292615261923121909740923061205210321075a885a75097609465b37563706285619261874196418641734163417190))).map Grid.toRows)
private def box27516_1_gram11_run32 : Option (Grid 12) := box27516_1_gram11_run32Rows.map Grid.ofRows
private theorem box27516_1_gram11_run32_eq : (box27516_1_gram11_run0.bind (run row27516Orientation.signs 25 0x975292615261923121909740923061205210321075a885a75097609465b37563706285619261874196418641734163417190)) = box27516_1_gram11_run32 := by decide +kernel

private theorem box27516_1_gram11_run : box27516_1_gram10_left.bind (run row27516Orientation.signs 57 0x975292615261923121909740923061205210321075a885a75097609465b3756370628561926187419641864173416341719021909270974092306120321075a873a86394609465b3706286917691874196414031719021606120861063946094819370627691849143914091964190317190) = box27516_1_gram11_run32 :=
  run_from_eq row27516Orientation.signs 32 25 0x975292615261923121909740923061205210321075a885a75097609465b3756370628561926187419641864173416341719021909270974092306120321075a873a86394609465b3706286917691874196414031719021606120861063946094819370627691849143914091964190317190 box27516_1_gram11_run0_eq (box27516_1_gram11_run32_eq)

def box27516_1_gram11 : Tree 12 := .close 57 0x975292615261923121909740923061205210321075a885a75097609465b3756370628561926187419641864173416341719021909270974092306120321075a873a86394609465b3706286917691874196414031719021606120861063946094819370627691849143914091964190317190
private theorem box27516_1_gram11_checked : box27516_1_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram11_run (by decide +kernel)

private def box27516_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram10_right.bind (run row27516Orientation.signs 32 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a98370627691874196417341602171902190a970927097407540923061203210a3986094a054706276914031a4907190a9702160b1956094a05484938193549143915091409196419031))).map Grid.toRows)
private def box27516_1_gram12_run0 : Option (Grid 12) := box27516_1_gram12_run0Rows.map Grid.ofRows
private theorem box27516_1_gram12_run0_eq : (box27516_1_gram10_right.bind (run row27516Orientation.signs 32 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a98370627691874196417341602171902190a970927097407540923061203210a3986094a054706276914031a4907190a9702160b1956094a05484938193549143915091409196419031)) = box27516_1_gram12_run0 := by decide +kernel

private def box27516_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram12_run0.bind (run row27516Orientation.signs 22 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a9837062769187419641))).map Grid.toRows)
private def box27516_1_gram12_run32 : Option (Grid 12) := box27516_1_gram12_run32Rows.map Grid.ofRows
private theorem box27516_1_gram12_run32_eq : (box27516_1_gram12_run0.bind (run row27516Orientation.signs 22 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a9837062769187419641)) = box27516_1_gram12_run32 := by decide +kernel

private theorem box27516_1_gram12_run : box27516_1_gram10_right.bind (run row27516Orientation.signs 54 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a98370627691874196417341602171902190a970927097407540923061203210a3986094a054706276914031a4907190a9702160b1956094a05484938193549143915091409196419031) = box27516_1_gram12_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a98370627691874196417341602171902190a970927097407540923061203210a3986094a054706276914031a4907190a9702160b1956094a05484938193549143915091409196419031 box27516_1_gram12_run0_eq (box27516_1_gram12_run32_eq)

def box27516_1_gram12 : Tree 12 := .close 54 0xba73b763ba53b7536372b762b26176206120321075a873a8a398b7a5ba9563946094a98370627691874196417341602171902190a970927097407540923061203210a3986094a054706276914031a4907190a9702160b1956094a05484938193549143915091409196419031
private theorem box27516_1_gram12_checked : box27516_1_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram12_run (by decide +kernel)

def box27516_1_gram10 : Tree 12 := .split 1 0x8593 1 9 (83199010142428) box27516_1_gram11 box27516_1_gram12
private theorem box27516_1_gram10_checked : box27516_1_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram10_run box27516_1_gram10_left_eq box27516_1_gram10_right_eq box27516_1_gram11_checked box27516_1_gram12_checked

def box27516_1_gram6 : Tree 12 := .split 16 0x73a87062769187417190706276917190706260948193a0834391809196419031 5 9 (-124819352739997) box27516_1_gram7 box27516_1_gram10
private theorem box27516_1_gram6_checked : box27516_1_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram6_run box27516_1_gram6_left_eq box27516_1_gram6_right_eq box27516_1_gram7_checked box27516_1_gram10_checked

def box27516_1_gram4 : Tree 12 := .split 0 0x0 1 9 (70576670871026) box27516_1_gram5 box27516_1_gram6
private theorem box27516_1_gram4_checked : box27516_1_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram4_run box27516_1_gram4_left_eq box27516_1_gram4_right_eq box27516_1_gram5_checked box27516_1_gram6_checked

def box27516_1_gram2 : Tree 12 := .split 1 0x7691 5 9 (-146576667241235) box27516_1_gram3 box27516_1_gram4
private theorem box27516_1_gram2_checked : box27516_1_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram2_run box27516_1_gram2_left_eq box27516_1_gram2_right_eq box27516_1_gram3_checked box27516_1_gram4_checked

private def box27516_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram1_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_1_gram13_run0 : Option (Grid 12) := box27516_1_gram13_run0Rows.map Grid.ofRows
private theorem box27516_1_gram13_run0_eq : (box27516_1_gram1_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_1_gram13_run0 := by decide +kernel

private theorem box27516_1_gram13_run : box27516_1_gram1_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_1_gram13_run0 :=
  box27516_1_gram13_run0_eq

private def box27516_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram13_run0 0 0 1 9 (121066027956634) false).map Grid.toRows)
private def box27516_1_gram13_left : Option (Grid 12) := box27516_1_gram13_leftRows.map Grid.ofRows
private theorem box27516_1_gram13_left_eq : splitChild? row27516Orientation.signs box27516_1_gram13_run0 0 0 1 9 (121066027956634) false = box27516_1_gram13_left := by decide +kernel

private def box27516_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram13_run0 0 0 1 9 (121066027956634) true).map Grid.toRows)
private def box27516_1_gram13_right : Option (Grid 12) := box27516_1_gram13_rightRows.map Grid.ofRows
private theorem box27516_1_gram13_right_eq : splitChild? row27516Orientation.signs box27516_1_gram13_run0 0 0 1 9 (121066027956634) true = box27516_1_gram13_right := by decide +kernel

private def box27516_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram13_left.bind (run row27516Orientation.signs 10 0x609470627691403121607194b093439160919031))).map Grid.toRows)
private def box27516_1_gram14_run0 : Option (Grid 12) := box27516_1_gram14_run0Rows.map Grid.ofRows
private theorem box27516_1_gram14_run0_eq : (box27516_1_gram13_left.bind (run row27516Orientation.signs 10 0x609470627691403121607194b093439160919031)) = box27516_1_gram14_run0 := by decide +kernel

private theorem box27516_1_gram14_run : box27516_1_gram13_left.bind (run row27516Orientation.signs 10 0x609470627691403121607194b093439160919031) = box27516_1_gram14_run0 :=
  box27516_1_gram14_run0_eq

private def box27516_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram14_run0 0 0 5 9 (-123329987992582) false).map Grid.toRows)
private def box27516_1_gram14_left : Option (Grid 12) := box27516_1_gram14_leftRows.map Grid.ofRows
private theorem box27516_1_gram14_left_eq : splitChild? row27516Orientation.signs box27516_1_gram14_run0 0 0 5 9 (-123329987992582) false = box27516_1_gram14_left := by decide +kernel

private def box27516_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram14_run0 0 0 5 9 (-123329987992582) true).map Grid.toRows)
private def box27516_1_gram14_right : Option (Grid 12) := box27516_1_gram14_rightRows.map Grid.ofRows
private theorem box27516_1_gram14_right_eq : splitChild? row27516Orientation.signs box27516_1_gram14_run0 0 0 5 9 (-123329987992582) true = box27516_1_gram14_right := by decide +kernel

private def box27516_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_1_gram15_run0 : Option (Grid 12) := box27516_1_gram15_run0Rows.map Grid.ofRows
private theorem box27516_1_gram15_run0_eq : (box27516_1_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_1_gram15_run0 := by decide +kernel

private theorem box27516_1_gram15_run : box27516_1_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_1_gram15_run0 :=
  box27516_1_gram15_run0_eq

def box27516_1_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_1_gram15_checked : box27516_1_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram15_run (by decide +kernel)

private def box27516_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram14_right.bind (run row27516Orientation.signs 2 0x65b9b195))).map Grid.toRows)
private def box27516_1_gram16_run0 : Option (Grid 12) := box27516_1_gram16_run0Rows.map Grid.ofRows
private theorem box27516_1_gram16_run0_eq : (box27516_1_gram14_right.bind (run row27516Orientation.signs 2 0x65b9b195)) = box27516_1_gram16_run0 := by decide +kernel

private theorem box27516_1_gram16_run : box27516_1_gram14_right.bind (run row27516Orientation.signs 2 0x65b9b195) = box27516_1_gram16_run0 :=
  box27516_1_gram16_run0_eq

private def box27516_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram16_run0 0 0 1 9 (108443688685232) false).map Grid.toRows)
private def box27516_1_gram16_left : Option (Grid 12) := box27516_1_gram16_leftRows.map Grid.ofRows
private theorem box27516_1_gram16_left_eq : splitChild? row27516Orientation.signs box27516_1_gram16_run0 0 0 1 9 (108443688685232) false = box27516_1_gram16_left := by decide +kernel

private def box27516_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_1_gram16_run0 0 0 1 9 (108443688685232) true).map Grid.toRows)
private def box27516_1_gram16_right : Option (Grid 12) := box27516_1_gram16_rightRows.map Grid.ofRows
private theorem box27516_1_gram16_right_eq : splitChild? row27516Orientation.signs box27516_1_gram16_run0 0 0 1 9 (108443688685232) true = box27516_1_gram16_right := by decide +kernel

private def box27516_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram16_left.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b740974087407540823061208510321075a86094706276918591809187415431403171902160b210b0956394b094609484938193b45370627691549143915091964190317190))).map Grid.toRows)
private def box27516_1_gram17_run0 : Option (Grid 12) := box27516_1_gram17_run0Rows.map Grid.ofRows
private theorem box27516_1_gram17_run0_eq : (box27516_1_gram16_left.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b740974087407540823061208510321075a86094706276918591809187415431403171902160b210b0956394b094609484938193b45370627691549143915091964190317190)) = box27516_1_gram17_run0 := by decide +kernel

private def box27516_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram17_run0.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b74097408740))).map Grid.toRows)
private def box27516_1_gram17_run32 : Option (Grid 12) := box27516_1_gram17_run32Rows.map Grid.ofRows
private theorem box27516_1_gram17_run32_eq : (box27516_1_gram17_run0.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b74097408740)) = box27516_1_gram17_run32 := by decide +kernel

private def box27516_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram17_run32.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261))).map Grid.toRows)
private def box27516_1_gram17_run64 : Option (Grid 12) := box27516_1_gram17_run64Rows.map Grid.ofRows
private theorem box27516_1_gram17_run64_eq : (box27516_1_gram17_run32.bind (run row27516Orientation.signs 32 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261)) = box27516_1_gram17_run64 := by decide +kernel

private def box27516_1_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram17_run64.bind (run row27516Orientation.signs 4 0x7532329192818261))).map Grid.toRows)
private def box27516_1_gram17_run96 : Option (Grid 12) := box27516_1_gram17_run96Rows.map Grid.ofRows
private theorem box27516_1_gram17_run96_eq : (box27516_1_gram17_run64.bind (run row27516Orientation.signs 4 0x7532329192818261)) = box27516_1_gram17_run96 := by decide +kernel

private theorem box27516_1_gram17_run : box27516_1_gram16_left.bind (run row27516Orientation.signs 100 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b740974087407540823061208510321075a86094706276918591809187415431403171902160b210b0956394b094609484938193b45370627691549143915091964190317190) = box27516_1_gram17_run96 :=
  run_from_eq row27516Orientation.signs 32 68 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b740974087407540823061208510321075a86094706276918591809187415431403171902160b210b0956394b094609484938193b45370627691549143915091964190317190 box27516_1_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 36 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b74097408740 box27516_1_gram17_run32_eq (run_from_eq row27516Orientation.signs 32 4 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261 box27516_1_gram17_run64_eq (box27516_1_gram17_run96_eq)))

def box27516_1_gram17 : Tree 12 := .close 100 0x75323291928182615261865153418621219054709240824082304230862061205210321075a873a8509885a792b642b632b6609465b3b273b763b75376536372b76270627691b261874196417341923171902190927032709740754092306120321075a873a885a76394609465b36372706276918741964173418490719021808270b740974087407540823061208510321075a86094706276918591809187415431403171902160b210b0956394b094609484938193b45370627691549143915091964190317190
private theorem box27516_1_gram17_checked : box27516_1_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_1_gram17_run (by decide +kernel)

private def box27516_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_1_gram18_run0 : Option (Grid 12) := box27516_1_gram18_run0Rows.map Grid.ofRows
private theorem box27516_1_gram18_run0_eq : (box27516_1_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_1_gram18_run0 := by decide +kernel

private theorem box27516_1_gram18_run : box27516_1_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_1_gram18_run0 :=
  box27516_1_gram18_run0_eq

def box27516_1_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_1_gram18_checked : box27516_1_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram18_run (by decide +kernel)

def box27516_1_gram16 : Tree 12 := .split 2 0x65b9b195 1 9 (108443688685232) box27516_1_gram17 box27516_1_gram18
private theorem box27516_1_gram16_checked : box27516_1_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram16_run box27516_1_gram16_left_eq box27516_1_gram16_right_eq box27516_1_gram17_checked box27516_1_gram18_checked

def box27516_1_gram14 : Tree 12 := .split 10 0x609470627691403121607194b093439160919031 5 9 (-123329987992582) box27516_1_gram15 box27516_1_gram16
private theorem box27516_1_gram14_checked : box27516_1_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram14_run box27516_1_gram14_left_eq box27516_1_gram14_right_eq box27516_1_gram15_checked box27516_1_gram16_checked

private def box27516_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_1_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_1_gram19_run0 : Option (Grid 12) := box27516_1_gram19_run0Rows.map Grid.ofRows
private theorem box27516_1_gram19_run0_eq : (box27516_1_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_1_gram19_run0 := by decide +kernel

private theorem box27516_1_gram19_run : box27516_1_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_1_gram19_run0 :=
  box27516_1_gram19_run0_eq

def box27516_1_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_1_gram19_checked : box27516_1_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_1_gram19_run (by decide +kernel)

def box27516_1_gram13 : Tree 12 := .split 1 0x96b1 1 9 (121066027956634) box27516_1_gram14 box27516_1_gram19
private theorem box27516_1_gram13_checked : box27516_1_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_1_gram13_run box27516_1_gram13_left_eq box27516_1_gram13_right_eq box27516_1_gram14_checked box27516_1_gram19_checked

def box27516_1_gram1 : Tree 12 := .split 0 0x0 1 9 (95821349413830) box27516_1_gram2 box27516_1_gram13
theorem box27516_1_gram1_checked : box27516_1_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_1_gram1_run box27516_1_gram1_left_eq box27516_1_gram1_right_eq box27516_1_gram2_checked box27516_1_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
