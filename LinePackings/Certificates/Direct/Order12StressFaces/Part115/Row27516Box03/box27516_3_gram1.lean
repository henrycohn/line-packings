module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box03.Bounds

/-! # Gram checks for row 27516 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_3_gram1_run : box27516_3_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram0_left

private def box27516_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram0_left 0 0 1 9 (96317658479016) false).map Grid.toRows)
private def box27516_3_gram1_left : Option (Grid 12) := box27516_3_gram1_leftRows.map Grid.ofRows
private theorem box27516_3_gram1_left_eq : splitChild? row27516Orientation.signs box27516_3_gram0_left 0 0 1 9 (96317658479016) false = box27516_3_gram1_left := by decide +kernel

private def box27516_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram0_left 0 0 1 9 (96317658479016) true).map Grid.toRows)
private def box27516_3_gram1_right : Option (Grid 12) := box27516_3_gram1_rightRows.map Grid.ofRows
private theorem box27516_3_gram1_right_eq : splitChild? row27516Orientation.signs box27516_3_gram0_left 0 0 1 9 (96317658479016) true = box27516_3_gram1_right := by decide +kernel

private def box27516_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram1_left.bind (run row27516Orientation.signs 2 0x71948193))).map Grid.toRows)
private def box27516_3_gram2_run0 : Option (Grid 12) := box27516_3_gram2_run0Rows.map Grid.ofRows
private theorem box27516_3_gram2_run0_eq : (box27516_3_gram1_left.bind (run row27516Orientation.signs 2 0x71948193)) = box27516_3_gram2_run0 := by decide +kernel

private theorem box27516_3_gram2_run : box27516_3_gram1_left.bind (run row27516Orientation.signs 2 0x71948193) = box27516_3_gram2_run0 :=
  box27516_3_gram2_run0_eq

private def box27516_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram2_run0 0 0 5 9 (-145839174827743) false).map Grid.toRows)
private def box27516_3_gram2_left : Option (Grid 12) := box27516_3_gram2_leftRows.map Grid.ofRows
private theorem box27516_3_gram2_left_eq : splitChild? row27516Orientation.signs box27516_3_gram2_run0 0 0 5 9 (-145839174827743) false = box27516_3_gram2_left := by decide +kernel

private def box27516_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram2_run0 0 0 5 9 (-145839174827743) true).map Grid.toRows)
private def box27516_3_gram2_right : Option (Grid 12) := box27516_3_gram2_rightRows.map Grid.ofRows
private theorem box27516_3_gram2_right_eq : splitChild? row27516Orientation.signs box27516_3_gram2_run0 0 0 5 9 (-145839174827743) true = box27516_3_gram2_right := by decide +kernel

private def box27516_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram2_left.bind (run row27516Orientation.signs 32 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741903171909510a398b8958193a9837062769173415041a39891a585946394609491849654859384935493a983ba5340319510a398a19843957594a95350415490))).map Grid.toRows)
private def box27516_3_gram3_run0 : Option (Grid 12) := box27516_3_gram3_run0Rows.map Grid.ofRows
private theorem box27516_3_gram3_run0_eq : (box27516_3_gram2_left.bind (run row27516Orientation.signs 32 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741903171909510a398b8958193a9837062769173415041a39891a585946394609491849654859384935493a983ba5340319510a398a19843957594a95350415490)) = box27516_3_gram3_run0 := by decide +kernel

private def box27516_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram3_run0.bind (run row27516Orientation.signs 32 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741))).map Grid.toRows)
private def box27516_3_gram3_run32 : Option (Grid 12) := box27516_3_gram3_run32Rows.map Grid.ofRows
private theorem box27516_3_gram3_run32_eq : (box27516_3_gram3_run0.bind (run row27516Orientation.signs 32 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741)) = box27516_3_gram3_run32 := by decide +kernel

private def box27516_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram3_run32.bind (run row27516Orientation.signs 8 0x6541612065b954b9609795b6b49696b5))).map Grid.toRows)
private def box27516_3_gram3_run64 : Option (Grid 12) := box27516_3_gram3_run64Rows.map Grid.ofRows
private theorem box27516_3_gram3_run64_eq : (box27516_3_gram3_run32.bind (run row27516Orientation.signs 8 0x6541612065b954b9609795b6b49696b5)) = box27516_3_gram3_run64 := by decide +kernel

private theorem box27516_3_gram3_run : box27516_3_gram2_left.bind (run row27516Orientation.signs 72 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741903171909510a398b8958193a9837062769173415041a39891a585946394609491849654859384935493a983ba5340319510a398a19843957594a95350415490) = box27516_3_gram3_run64 :=
  run_from_eq row27516Orientation.signs 32 40 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741903171909510a398b8958193a9837062769173415041a39891a585946394609491849654859384935493a983ba5340319510a398a19843957594a95350415490 box27516_3_gram3_run0_eq (run_from_eq row27516Orientation.signs 32 8 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741 box27516_3_gram3_run32_eq (box27516_3_gram3_run64_eq))

def box27516_3_gram3 : Tree 12 := .close 72 0x6541612065b954b9609795b6b49696b5657497649654765475a37653706276915491903161209510a39896b56574735476b365b3b7a375a3a983b7a875a873a8a39891a5ba95b764a983b45354918741903171909510a398b8958193a9837062769173415041a39891a585946394609491849654859384935493a983ba5340319510a398a19843957594a95350415490
private theorem box27516_3_gram3_checked : box27516_3_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram3_run (by decide +kernel)

private theorem box27516_3_gram4_run : box27516_3_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram2_right

private def box27516_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram2_right 0 0 1 9 (71718816050340) false).map Grid.toRows)
private def box27516_3_gram4_left : Option (Grid 12) := box27516_3_gram4_leftRows.map Grid.ofRows
private theorem box27516_3_gram4_left_eq : splitChild? row27516Orientation.signs box27516_3_gram2_right 0 0 1 9 (71718816050340) false = box27516_3_gram4_left := by decide +kernel

private def box27516_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram2_right 0 0 1 9 (71718816050340) true).map Grid.toRows)
private def box27516_3_gram4_right : Option (Grid 12) := box27516_3_gram4_rightRows.map Grid.ofRows
private theorem box27516_3_gram4_right_eq : splitChild? row27516Orientation.signs box27516_3_gram2_right 0 0 1 9 (71718816050340) true = box27516_3_gram4_right := by decide +kernel

private def box27516_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram4_left.bind (run row27516Orientation.signs 32 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270974092306120321073a863946094918465b384938193706286917691439187419641403171902160612063948194719460949184849343918091409196419041))).map Grid.toRows)
private def box27516_3_gram5_run0 : Option (Grid 12) := box27516_3_gram5_run0Rows.map Grid.ofRows
private theorem box27516_3_gram5_run0_eq : (box27516_3_gram4_left.bind (run row27516Orientation.signs 32 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270974092306120321073a863946094918465b384938193706286917691439187419641403171902160612063948194719460949184849343918091409196419041)) = box27516_3_gram5_run0 := by decide +kernel

private def box27516_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram5_run0.bind (run row27516Orientation.signs 25 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270))).map Grid.toRows)
private def box27516_3_gram5_run32 : Option (Grid 12) := box27516_3_gram5_run32Rows.map Grid.ofRows
private theorem box27516_3_gram5_run32_eq : (box27516_3_gram5_run0.bind (run row27516Orientation.signs 25 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270)) = box27516_3_gram5_run32 := by decide +kernel

private theorem box27516_3_gram5_run : box27516_3_gram4_left.bind (run row27516Orientation.signs 57 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270974092306120321073a863946094918465b384938193706286917691439187419641403171902160612063948194719460949184849343918091409196419041) = box27516_3_gram5_run32 :=
  run_from_eq row27516Orientation.signs 32 25 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270974092306120321073a863946094918465b384938193706286917691439187419641403171902160612063948194719460949184849343918091409196419041 box27516_3_gram5_run0_eq (box27516_3_gram5_run32_eq)

def box27516_3_gram5 : Tree 12 := .close 57 0x5372526121906120321075a873a885a7609465b3756392818561536192618261874196417341403186217190219092708270974092306120321073a863946094918465b384938193706286917691439187419641403171902160612063948194719460949184849343918091409196419041
private theorem box27516_3_gram5_checked : box27516_3_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram5_run (by decide +kernel)

private def box27516_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram4_right.bind (run row27516Orientation.signs 10 0x706276917190706276916094a083809196419031))).map Grid.toRows)
private def box27516_3_gram6_run0 : Option (Grid 12) := box27516_3_gram6_run0Rows.map Grid.ofRows
private theorem box27516_3_gram6_run0_eq : (box27516_3_gram4_right.bind (run row27516Orientation.signs 10 0x706276917190706276916094a083809196419031)) = box27516_3_gram6_run0 := by decide +kernel

private theorem box27516_3_gram6_run : box27516_3_gram4_right.bind (run row27516Orientation.signs 10 0x706276917190706276916094a083809196419031) = box27516_3_gram6_run0 :=
  box27516_3_gram6_run0_eq

private def box27516_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram6_run0 0 0 5 9 (-124610001313251) false).map Grid.toRows)
private def box27516_3_gram6_left : Option (Grid 12) := box27516_3_gram6_leftRows.map Grid.ofRows
private theorem box27516_3_gram6_left_eq : splitChild? row27516Orientation.signs box27516_3_gram6_run0 0 0 5 9 (-124610001313251) false = box27516_3_gram6_left := by decide +kernel

private def box27516_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram6_run0 0 0 5 9 (-124610001313251) true).map Grid.toRows)
private def box27516_3_gram6_right : Option (Grid 12) := box27516_3_gram6_rightRows.map Grid.ofRows
private theorem box27516_3_gram6_right_eq : splitChild? row27516Orientation.signs box27516_3_gram6_run0 0 0 5 9 (-124610001313251) true = box27516_3_gram6_right := by decide +kernel

private def box27516_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram6_left.bind (run row27516Orientation.signs 6 0xa970a398a054a95354915091))).map Grid.toRows)
private def box27516_3_gram7_run0 : Option (Grid 12) := box27516_3_gram7_run0Rows.map Grid.ofRows
private theorem box27516_3_gram7_run0_eq : (box27516_3_gram6_left.bind (run row27516Orientation.signs 6 0xa970a398a054a95354915091)) = box27516_3_gram7_run0 := by decide +kernel

private theorem box27516_3_gram7_run : box27516_3_gram6_left.bind (run row27516Orientation.signs 6 0xa970a398a054a95354915091) = box27516_3_gram7_run0 :=
  box27516_3_gram7_run0_eq

private def box27516_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram7_run0 0 0 1 9 (84018237264678) false).map Grid.toRows)
private def box27516_3_gram7_left : Option (Grid 12) := box27516_3_gram7_leftRows.map Grid.ofRows
private theorem box27516_3_gram7_left_eq : splitChild? row27516Orientation.signs box27516_3_gram7_run0 0 0 1 9 (84018237264678) false = box27516_3_gram7_left := by decide +kernel

private def box27516_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram7_run0 0 0 1 9 (84018237264678) true).map Grid.toRows)
private def box27516_3_gram7_right : Option (Grid 12) := box27516_3_gram7_rightRows.map Grid.ofRows
private theorem box27516_3_gram7_right_eq : splitChild? row27516Orientation.signs box27516_3_gram7_run0 0 0 1 9 (84018237264678) true = box27516_3_gram7_right := by decide +kernel

private def box27516_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram7_left.bind (run row27516Orientation.signs 32 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394609465b3a983706276918741964140317190a970216061205210a39863946094b764a0548193a983a083b4537062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_3_gram8_run0 : Option (Grid 12) := box27516_3_gram8_run0Rows.map Grid.ofRows
private theorem box27516_3_gram8_run0_eq : (box27516_3_gram7_left.bind (run row27516Orientation.signs 32 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394609465b3a983706276918741964140317190a970216061205210a39863946094b764a0548193a983a083b4537062769154914391809150914091964190317190)) = box27516_3_gram8_run0 := by decide +kernel

private def box27516_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram8_run0.bind (run row27516Orientation.signs 22 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394))).map Grid.toRows)
private def box27516_3_gram8_run32 : Option (Grid 12) := box27516_3_gram8_run32Rows.map Grid.ofRows
private theorem box27516_3_gram8_run32_eq : (box27516_3_gram8_run0.bind (run row27516Orientation.signs 22 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394)) = box27516_3_gram8_run32 := by decide +kernel

private theorem box27516_3_gram8_run : box27516_3_gram7_left.bind (run row27516Orientation.signs 54 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394609465b3a983706276918741964140317190a970216061205210a39863946094b764a0548193a983a083b4537062769154914391809150914091964190317190) = box27516_3_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394609465b3a983706276918741964140317190a970216061205210a39863946094b764a0548193a983a083b4537062769154914391809150914091964190317190 box27516_3_gram8_run0_eq (box27516_3_gram8_run32_eq)

def box27516_3_gram8 : Tree 12 := .close 54 0xba95ba7575b3b7a375a3a983ba73b763ba53635252617341719021909270974092306120321073a8a3986394609465b3a983706276918741964140317190a970216061205210a39863946094b764a0548193a983a083b4537062769154914391809150914091964190317190
private theorem box27516_3_gram8_checked : box27516_3_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram8_run (by decide +kernel)

private def box27516_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram9_run0 : Option (Grid 12) := box27516_3_gram9_run0Rows.map Grid.ofRows
private theorem box27516_3_gram9_run0_eq : (box27516_3_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram9_run0 := by decide +kernel

private theorem box27516_3_gram9_run : box27516_3_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram9_run0 :=
  box27516_3_gram9_run0_eq

def box27516_3_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram9_checked : box27516_3_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram9_run (by decide +kernel)

def box27516_3_gram7 : Tree 12 := .split 6 0xa970a398a054a95354915091 1 9 (84018237264678) box27516_3_gram8 box27516_3_gram9
private theorem box27516_3_gram7_checked : box27516_3_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram7_run box27516_3_gram7_left_eq box27516_3_gram7_right_eq box27516_3_gram8_checked box27516_3_gram9_checked

private def box27516_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram6_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_3_gram10_run0 : Option (Grid 12) := box27516_3_gram10_run0Rows.map Grid.ofRows
private theorem box27516_3_gram10_run0_eq : (box27516_3_gram6_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_3_gram10_run0 := by decide +kernel

private theorem box27516_3_gram10_run : box27516_3_gram6_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_3_gram10_run0 :=
  box27516_3_gram10_run0_eq

private def box27516_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram10_run0 0 0 1 9 (84018237264678) false).map Grid.toRows)
private def box27516_3_gram10_left : Option (Grid 12) := box27516_3_gram10_leftRows.map Grid.ofRows
private theorem box27516_3_gram10_left_eq : splitChild? row27516Orientation.signs box27516_3_gram10_run0 0 0 1 9 (84018237264678) false = box27516_3_gram10_left := by decide +kernel

private def box27516_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram10_run0 0 0 1 9 (84018237264678) true).map Grid.toRows)
private def box27516_3_gram10_right : Option (Grid 12) := box27516_3_gram10_rightRows.map Grid.ofRows
private theorem box27516_3_gram10_right_eq : splitChild? row27516Orientation.signs box27516_3_gram10_run0 0 0 1 9 (84018237264678) true = box27516_3_gram10_right := by decide +kernel

private def box27516_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram10_left.bind (run row27516Orientation.signs 32 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270974092306120321075a873a86394609465b370628691769184918091874196414031719021606120861063946094819370627691849143914091964190317190))).map Grid.toRows)
private def box27516_3_gram11_run0 : Option (Grid 12) := box27516_3_gram11_run0Rows.map Grid.ofRows
private theorem box27516_3_gram11_run0_eq : (box27516_3_gram10_left.bind (run row27516Orientation.signs 32 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270974092306120321075a873a86394609465b370628691769184918091874196414031719021606120861063946094819370627691849143914091964190317190)) = box27516_3_gram11_run0 := by decide +kernel

private def box27516_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram11_run0.bind (run row27516Orientation.signs 32 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270))).map Grid.toRows)
private def box27516_3_gram11_run32 : Option (Grid 12) := box27516_3_gram11_run32Rows.map Grid.ofRows
private theorem box27516_3_gram11_run32_eq : (box27516_3_gram11_run0.bind (run row27516Orientation.signs 32 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270)) = box27516_3_gram11_run32 := by decide +kernel

private def box27516_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram11_run32.bind (run row27516Orientation.signs 10 0x408787a575b3b763b7537092b76285615361b261))).map Grid.toRows)
private def box27516_3_gram11_run64 : Option (Grid 12) := box27516_3_gram11_run64Rows.map Grid.ofRows
private theorem box27516_3_gram11_run64_eq : (box27516_3_gram11_run32.bind (run row27516Orientation.signs 10 0x408787a575b3b763b7537092b76285615361b261)) = box27516_3_gram11_run64 := by decide +kernel

private theorem box27516_3_gram11_run : box27516_3_gram10_left.bind (run row27516Orientation.signs 74 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270974092306120321075a873a86394609465b370628691769184918091874196414031719021606120861063946094819370627691849143914091964190317190) = box27516_3_gram11_run64 :=
  run_from_eq row27516Orientation.signs 32 42 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270974092306120321075a873a86394609465b370628691769184918091874196414031719021606120861063946094819370627691849143914091964190317190 box27516_3_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 10 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270 box27516_3_gram11_run32_eq (box27516_3_gram11_run64_eq))

def box27516_3_gram11 : Tree 12 := .close 74 0x408787a575b3b763b7537092b76285615361b26192618741734192318621632171902190974092306120321075a873a885a7b1656394609465b3b763756370629281826187419641864173417190219092708270974092306120321075a873a86394609465b370628691769184918091874196414031719021606120861063946094819370627691849143914091964190317190
private theorem box27516_3_gram11_checked : box27516_3_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram11_run (by decide +kernel)

private def box27516_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram10_right.bind (run row27516Orientation.signs 32 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a98370627691874196417190a97097406120a3986094a0547062769184914031a4907190a9706094a0548193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_3_gram12_run0 : Option (Grid 12) := box27516_3_gram12_run0Rows.map Grid.ofRows
private theorem box27516_3_gram12_run0_eq : (box27516_3_gram10_right.bind (run row27516Orientation.signs 32 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a98370627691874196417190a97097406120a3986094a0547062769184914031a4907190a9706094a0548193a0837062769154914391809150914091964190317190)) = box27516_3_gram12_run0 := by decide +kernel

private def box27516_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram12_run0.bind (run row27516Orientation.signs 18 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a983))).map Grid.toRows)
private def box27516_3_gram12_run32 : Option (Grid 12) := box27516_3_gram12_run32Rows.map Grid.ofRows
private theorem box27516_3_gram12_run32_eq : (box27516_3_gram12_run0.bind (run row27516Orientation.signs 18 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a983)) = box27516_3_gram12_run32 := by decide +kernel

private theorem box27516_3_gram12_run : box27516_3_gram10_right.bind (run row27516Orientation.signs 50 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a98370627691874196417190a97097406120a3986094a0547062769184914031a4907190a9706094a0548193a0837062769154914391809150914091964190317190) = box27516_3_gram12_run32 :=
  run_from_eq row27516Orientation.signs 32 18 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a98370627691874196417190a97097406120a3986094a0547062769184914031a4907190a9706094a0548193a0837062769154914391809150914091964190317190 box27516_3_gram12_run0_eq (box27516_3_gram12_run32_eq)

def box27516_3_gram12 : Tree 12 := .close 50 0x63b56375657465b375a354a37341634175907190a470612073a8a398a09863946094a98370627691874196417190a97097406120a3986094a0547062769184914031a4907190a9706094a0548193a0837062769154914391809150914091964190317190
private theorem box27516_3_gram12_checked : box27516_3_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram12_run (by decide +kernel)

def box27516_3_gram10 : Tree 12 := .split 1 0x8593 1 9 (84018237264678) box27516_3_gram11 box27516_3_gram12
private theorem box27516_3_gram10_checked : box27516_3_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram10_run box27516_3_gram10_left_eq box27516_3_gram10_right_eq box27516_3_gram11_checked box27516_3_gram12_checked

def box27516_3_gram6 : Tree 12 := .split 10 0x706276917190706276916094a083809196419031 5 9 (-124610001313251) box27516_3_gram7 box27516_3_gram10
private theorem box27516_3_gram6_checked : box27516_3_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram6_run box27516_3_gram6_left_eq box27516_3_gram6_right_eq box27516_3_gram7_checked box27516_3_gram10_checked

def box27516_3_gram4 : Tree 12 := .split 0 0x0 1 9 (71718816050340) box27516_3_gram5 box27516_3_gram6
private theorem box27516_3_gram4_checked : box27516_3_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram4_run box27516_3_gram4_left_eq box27516_3_gram4_right_eq box27516_3_gram5_checked box27516_3_gram6_checked

def box27516_3_gram2 : Tree 12 := .split 2 0x71948193 5 9 (-145839174827743) box27516_3_gram3 box27516_3_gram4
private theorem box27516_3_gram2_checked : box27516_3_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram2_run box27516_3_gram2_left_eq box27516_3_gram2_right_eq box27516_3_gram3_checked box27516_3_gram4_checked

private theorem box27516_3_gram13_run : box27516_3_gram1_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram1_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram1_right

private def box27516_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram1_right 0 0 1 9 (120916500907692) false).map Grid.toRows)
private def box27516_3_gram13_left : Option (Grid 12) := box27516_3_gram13_leftRows.map Grid.ofRows
private theorem box27516_3_gram13_left_eq : splitChild? row27516Orientation.signs box27516_3_gram1_right 0 0 1 9 (120916500907692) false = box27516_3_gram13_left := by decide +kernel

private def box27516_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram1_right 0 0 1 9 (120916500907692) true).map Grid.toRows)
private def box27516_3_gram13_right : Option (Grid 12) := box27516_3_gram13_rightRows.map Grid.ofRows
private theorem box27516_3_gram13_right_eq : splitChild? row27516Orientation.signs box27516_3_gram1_right 0 0 1 9 (120916500907692) true = box27516_3_gram13_right := by decide +kernel

private def box27516_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram13_left.bind (run row27516Orientation.signs 6 0x40312160b093439160919031))).map Grid.toRows)
private def box27516_3_gram14_run0 : Option (Grid 12) := box27516_3_gram14_run0Rows.map Grid.ofRows
private theorem box27516_3_gram14_run0_eq : (box27516_3_gram13_left.bind (run row27516Orientation.signs 6 0x40312160b093439160919031)) = box27516_3_gram14_run0 := by decide +kernel

private theorem box27516_3_gram14_run : box27516_3_gram13_left.bind (run row27516Orientation.signs 6 0x40312160b093439160919031) = box27516_3_gram14_run0 :=
  box27516_3_gram14_run0_eq

private def box27516_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram14_run0 0 0 5 9 (-122672236436318) false).map Grid.toRows)
private def box27516_3_gram14_left : Option (Grid 12) := box27516_3_gram14_leftRows.map Grid.ofRows
private theorem box27516_3_gram14_left_eq : splitChild? row27516Orientation.signs box27516_3_gram14_run0 0 0 5 9 (-122672236436318) false = box27516_3_gram14_left := by decide +kernel

private def box27516_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram14_run0 0 0 5 9 (-122672236436318) true).map Grid.toRows)
private def box27516_3_gram14_right : Option (Grid 12) := box27516_3_gram14_rightRows.map Grid.ofRows
private theorem box27516_3_gram14_right_eq : splitChild? row27516Orientation.signs box27516_3_gram14_run0 0 0 5 9 (-122672236436318) true = box27516_3_gram14_right := by decide +kernel

private def box27516_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram15_run0 : Option (Grid 12) := box27516_3_gram15_run0Rows.map Grid.ofRows
private theorem box27516_3_gram15_run0_eq : (box27516_3_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram15_run0 := by decide +kernel

private theorem box27516_3_gram15_run : box27516_3_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram15_run0 :=
  box27516_3_gram15_run0_eq

def box27516_3_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram15_checked : box27516_3_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram15_run (by decide +kernel)

private def box27516_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195))).map Grid.toRows)
private def box27516_3_gram16_run0 : Option (Grid 12) := box27516_3_gram16_run0Rows.map Grid.ofRows
private theorem box27516_3_gram16_run0_eq : (box27516_3_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195)) = box27516_3_gram16_run0 := by decide +kernel

private theorem box27516_3_gram16_run : box27516_3_gram14_right.bind (run row27516Orientation.signs 2 0x65b1b195) = box27516_3_gram16_run0 :=
  box27516_3_gram16_run0_eq

private def box27516_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram16_run0 0 0 1 9 (108617079693354) false).map Grid.toRows)
private def box27516_3_gram16_left : Option (Grid 12) := box27516_3_gram16_leftRows.map Grid.ofRows
private theorem box27516_3_gram16_left_eq : splitChild? row27516Orientation.signs box27516_3_gram16_run0 0 0 1 9 (108617079693354) false = box27516_3_gram16_left := by decide +kernel

private def box27516_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram16_run0 0 0 1 9 (108617079693354) true).map Grid.toRows)
private def box27516_3_gram16_right : Option (Grid 12) := box27516_3_gram16_rightRows.map Grid.ofRows
private theorem box27516_3_gram16_right_eq : splitChild? row27516Orientation.signs box27516_3_gram16_run0 0 0 1 9 (108617079693354) true = box27516_3_gram16_right := by decide +kernel

private def box27516_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram16_left.bind (run row27516Orientation.signs 32 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b7409740874092308230321060947062769180915431403171902160b2105210b09563947194b0946094a05484938193a083b453706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_3_gram17_run0 : Option (Grid 12) := box27516_3_gram17_run0Rows.map Grid.ofRows
private theorem box27516_3_gram17_run0_eq : (box27516_3_gram16_left.bind (run row27516Orientation.signs 32 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b7409740874092308230321060947062769180915431403171902160b2105210b09563947194b0946094a05484938193a083b453706276915491439180915091964190317190)) = box27516_3_gram17_run0 := by decide +kernel

private def box27516_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram17_run0.bind (run row27516Orientation.signs 32 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b74097408740))).map Grid.toRows)
private def box27516_3_gram17_run32 : Option (Grid 12) := box27516_3_gram17_run32Rows.map Grid.ofRows
private theorem box27516_3_gram17_run32_eq : (box27516_3_gram17_run0.bind (run row27516Orientation.signs 32 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b74097408740)) = box27516_3_gram17_run32 := by decide +kernel

private def box27516_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram17_run32.bind (run row27516Orientation.signs 13 0x96b5967565747564765476b365b3b7a375a3b762635252612190))).map Grid.toRows)
private def box27516_3_gram17_run64 : Option (Grid 12) := box27516_3_gram17_run64Rows.map Grid.ofRows
private theorem box27516_3_gram17_run64_eq : (box27516_3_gram17_run32.bind (run row27516Orientation.signs 13 0x96b5967565747564765476b365b3b7a375a3b762635252612190)) = box27516_3_gram17_run64 := by decide +kernel

private theorem box27516_3_gram17_run : box27516_3_gram16_left.bind (run row27516Orientation.signs 77 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b7409740874092308230321060947062769180915431403171902160b2105210b09563947194b0946094a05484938193a083b453706276915491439180915091964190317190) = box27516_3_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 45 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b7409740874092308230321060947062769180915431403171902160b2105210b09563947194b0946094a05484938193a083b453706276915491439180915091964190317190 box27516_3_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 13 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b74097408740 box27516_3_gram17_run32_eq (box27516_3_gram17_run64_eq))

def box27516_3_gram17 : Tree 12 := .close 77 0x96b5967565747564765476b365b3b7a375a3b762635252612190321073a8a39892b6ba95617465b3a98363727691b26187417341923171902180a9708270974082303210a39870627691874171902180a9708270b7409740874092308230321060947062769180915431403171902160b2105210b09563947194b0946094a05484938193a083b453706276915491439180915091964190317190
private theorem box27516_3_gram17_checked : box27516_3_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram17_run (by decide +kernel)

private def box27516_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram18_run0 : Option (Grid 12) := box27516_3_gram18_run0Rows.map Grid.ofRows
private theorem box27516_3_gram18_run0_eq : (box27516_3_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram18_run0 := by decide +kernel

private theorem box27516_3_gram18_run : box27516_3_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram18_run0 :=
  box27516_3_gram18_run0_eq

def box27516_3_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram18_checked : box27516_3_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram18_run (by decide +kernel)

def box27516_3_gram16 : Tree 12 := .split 2 0x65b1b195 1 9 (108617079693354) box27516_3_gram17 box27516_3_gram18
private theorem box27516_3_gram16_checked : box27516_3_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram16_run box27516_3_gram16_left_eq box27516_3_gram16_right_eq box27516_3_gram17_checked box27516_3_gram18_checked

def box27516_3_gram14 : Tree 12 := .split 6 0x40312160b093439160919031 5 9 (-122672236436318) box27516_3_gram15 box27516_3_gram16
private theorem box27516_3_gram14_checked : box27516_3_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram14_run box27516_3_gram14_left_eq box27516_3_gram14_right_eq box27516_3_gram15_checked box27516_3_gram16_checked

private def box27516_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram19_run0 : Option (Grid 12) := box27516_3_gram19_run0Rows.map Grid.ofRows
private theorem box27516_3_gram19_run0_eq : (box27516_3_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram19_run0 := by decide +kernel

private theorem box27516_3_gram19_run : box27516_3_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram19_run0 :=
  box27516_3_gram19_run0_eq

def box27516_3_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram19_checked : box27516_3_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram19_run (by decide +kernel)

def box27516_3_gram13 : Tree 12 := .split 0 0x0 1 9 (120916500907692) box27516_3_gram14 box27516_3_gram19
private theorem box27516_3_gram13_checked : box27516_3_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram13_run box27516_3_gram13_left_eq box27516_3_gram13_right_eq box27516_3_gram14_checked box27516_3_gram19_checked

def box27516_3_gram1 : Tree 12 := .split 0 0x0 1 9 (96317658479016) box27516_3_gram2 box27516_3_gram13
theorem box27516_3_gram1_checked : box27516_3_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram1_run box27516_3_gram1_left_eq box27516_3_gram1_right_eq box27516_3_gram2_checked box27516_3_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
