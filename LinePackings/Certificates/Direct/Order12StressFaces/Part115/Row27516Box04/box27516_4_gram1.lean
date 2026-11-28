module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds

/-! # Gram checks for row 27516 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_4_gram1_run : box27516_4_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram0_left

private def box27516_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram0_left 0 0 1 9 (96563697165873) false).map Grid.toRows)
private def box27516_4_gram1_left : Option (Grid 12) := box27516_4_gram1_leftRows.map Grid.ofRows
private theorem box27516_4_gram1_left_eq : splitChild? row27516Orientation.signs box27516_4_gram0_left 0 0 1 9 (96563697165873) false = box27516_4_gram1_left := by decide +kernel

private def box27516_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram0_left 0 0 1 9 (96563697165873) true).map Grid.toRows)
private def box27516_4_gram1_right : Option (Grid 12) := box27516_4_gram1_rightRows.map Grid.ofRows
private theorem box27516_4_gram1_right_eq : splitChild? row27516Orientation.signs box27516_4_gram0_left 0 0 1 9 (96563697165873) true = box27516_4_gram1_right := by decide +kernel

private def box27516_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram1_left.bind (run row27516Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27516_4_gram2_run0 : Option (Grid 12) := box27516_4_gram2_run0Rows.map Grid.ofRows
private theorem box27516_4_gram2_run0_eq : (box27516_4_gram1_left.bind (run row27516Orientation.signs 1 0x8193)) = box27516_4_gram2_run0 := by decide +kernel

private theorem box27516_4_gram2_run : box27516_4_gram1_left.bind (run row27516Orientation.signs 1 0x8193) = box27516_4_gram2_run0 :=
  box27516_4_gram2_run0_eq

private def box27516_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram2_run0 0 0 5 9 (-145456575067580) false).map Grid.toRows)
private def box27516_4_gram2_left : Option (Grid 12) := box27516_4_gram2_leftRows.map Grid.ofRows
private theorem box27516_4_gram2_left_eq : splitChild? row27516Orientation.signs box27516_4_gram2_run0 0 0 5 9 (-145456575067580) false = box27516_4_gram2_left := by decide +kernel

private def box27516_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram2_run0 0 0 5 9 (-145456575067580) true).map Grid.toRows)
private def box27516_4_gram2_right : Option (Grid 12) := box27516_4_gram2_rightRows.map Grid.ofRows
private theorem box27516_4_gram2_right_eq : splitChild? row27516Orientation.signs box27516_4_gram2_run0 0 0 5 9 (-145456575067580) true = box27516_4_gram2_right := by decide +kernel

private def box27516_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram2_left.bind (run row27516Orientation.signs 32 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a983549187417341504190317190a39891a58193a983b4537062903176409510a39891a560949184965484935493a983504140319510a398a1984395a953549150415490))).map Grid.toRows)
private def box27516_4_gram3_run0 : Option (Grid 12) := box27516_4_gram3_run0Rows.map Grid.ofRows
private theorem box27516_4_gram3_run0_eq : (box27516_4_gram2_left.bind (run row27516Orientation.signs 32 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a983549187417341504190317190a39891a58193a983b4537062903176409510a39891a560949184965484935493a983504140319510a398a1984395a953549150415490)) = box27516_4_gram3_run0 := by decide +kernel

private def box27516_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram3_run0.bind (run row27516Orientation.signs 32 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a9835491))).map Grid.toRows)
private def box27516_4_gram3_run32 : Option (Grid 12) := box27516_4_gram3_run32Rows.map Grid.ofRows
private theorem box27516_4_gram3_run32_eq : (box27516_4_gram3_run0.bind (run row27516Orientation.signs 32 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a9835491)) = box27516_4_gram3_run32 := by decide +kernel

private theorem box27516_4_gram3_run : box27516_4_gram2_left.bind (run row27516Orientation.signs 64 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a983549187417341504190317190a39891a58193a983b4537062903176409510a39891a560949184965484935493a983504140319510a398a1984395a953549150415490) = box27516_4_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 32 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a983549187417341504190317190a39891a58193a983b4537062903176409510a39891a560949184965484935493a983504140319510a398a1984395a953549150415490 box27516_4_gram3_run0_eq (box27516_4_gram3_run32_eq)

def box27516_4_gram3 : Tree 12 := .close 64 0x95b696b565747564965475a3549165b9a39896b591a56574735476b365b3b7a375a3a9839510b7a875a873a8a398ba95b89585946394b76496548593a983549187417341504190317190a39891a58193a983b4537062903176409510a39891a560949184965484935493a983504140319510a398a1984395a953549150415490
private theorem box27516_4_gram3_checked : box27516_4_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram3_run (by decide +kernel)

private theorem box27516_4_gram4_run : box27516_4_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_4_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_4_gram2_right

private def box27516_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram2_right 0 0 1 9 (72290079314146) false).map Grid.toRows)
private def box27516_4_gram4_left : Option (Grid 12) := box27516_4_gram4_leftRows.map Grid.ofRows
private theorem box27516_4_gram4_left_eq : splitChild? row27516Orientation.signs box27516_4_gram2_right 0 0 1 9 (72290079314146) false = box27516_4_gram4_left := by decide +kernel

private def box27516_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram2_right 0 0 1 9 (72290079314146) true).map Grid.toRows)
private def box27516_4_gram4_right : Option (Grid 12) := box27516_4_gram4_rightRows.map Grid.ofRows
private theorem box27516_4_gram4_right_eq : splitChild? row27516Orientation.signs box27516_4_gram2_right 0 0 1 9 (72290079314146) true = box27516_4_gram4_right := by decide +kernel

private def box27516_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram4_left.bind (run row27516Orientation.signs 32 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b375637062769192818561536192618261874196417341862160217190219092708270974092306120321073a863946094918465b38493706286917691439180918741964140317190216061206394819471946094918484934391409196419041))).map Grid.toRows)
private def box27516_4_gram5_run0 : Option (Grid 12) := box27516_4_gram5_run0Rows.map Grid.ofRows
private theorem box27516_4_gram5_run0_eq : (box27516_4_gram4_left.bind (run row27516Orientation.signs 32 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b375637062769192818561536192618261874196417341862160217190219092708270974092306120321073a863946094918465b38493706286917691439180918741964140317190216061206394819471946094918484934391409196419041)) = box27516_4_gram5_run0 := by decide +kernel

private def box27516_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram5_run0.bind (run row27516Orientation.signs 32 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b37563706276919281856153619261826187419641734186216021719021909270))).map Grid.toRows)
private def box27516_4_gram5_run32 : Option (Grid 12) := box27516_4_gram5_run32Rows.map Grid.ofRows
private theorem box27516_4_gram5_run32_eq : (box27516_4_gram5_run0.bind (run row27516Orientation.signs 32 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b37563706276919281856153619261826187419641734186216021719021909270)) = box27516_4_gram5_run32 := by decide +kernel

private def box27516_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram5_run32.bind (run row27516Orientation.signs 9 0x706575b365b365735073b763765370627352))).map Grid.toRows)
private def box27516_4_gram5_run64 : Option (Grid 12) := box27516_4_gram5_run64Rows.map Grid.ofRows
private theorem box27516_4_gram5_run64_eq : (box27516_4_gram5_run32.bind (run row27516Orientation.signs 9 0x706575b365b365735073b763765370627352)) = box27516_4_gram5_run64 := by decide +kernel

private theorem box27516_4_gram5_run : box27516_4_gram4_left.bind (run row27516Orientation.signs 73 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b375637062769192818561536192618261874196417341862160217190219092708270974092306120321073a863946094918465b38493706286917691439180918741964140317190216061206394819471946094918484934391409196419041) = box27516_4_gram5_run64 :=
  run_from_eq row27516Orientation.signs 32 41 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b375637062769192818561536192618261874196417341862160217190219092708270974092306120321073a863946094918465b38493706286917691439180918741964140317190216061206394819471946094918484934391409196419041 box27516_4_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 9 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b37563706276919281856153619261826187419641734186216021719021909270 box27516_4_gram5_run32_eq (box27516_4_gram5_run64_eq))

def box27516_4_gram5 : Tree 12 := .close 73 0x706575b365b365735073b7637653706273525361526150617651632160217190219076206120321075a873a885a7609465b375637062769192818561536192618261874196417341862160217190219092708270974092306120321073a863946094918465b38493706286917691439180918741964140317190216061206394819471946094918484934391409196419041
private theorem box27516_4_gram5_checked : box27516_4_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram5_run (by decide +kernel)

private def box27516_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190706260948193769196419031))).map Grid.toRows)
private def box27516_4_gram6_run0 : Option (Grid 12) := box27516_4_gram6_run0Rows.map Grid.ofRows
private theorem box27516_4_gram6_run0_eq : (box27516_4_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190706260948193769196419031)) = box27516_4_gram6_run0 := by decide +kernel

private theorem box27516_4_gram6_run : box27516_4_gram4_right.bind (run row27516Orientation.signs 9 0x706276917190706260948193769196419031) = box27516_4_gram6_run0 :=
  box27516_4_gram6_run0_eq

private def box27516_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram6_run0 0 0 5 9 (-124495486303347) false).map Grid.toRows)
private def box27516_4_gram6_left : Option (Grid 12) := box27516_4_gram6_leftRows.map Grid.ofRows
private theorem box27516_4_gram6_left_eq : splitChild? row27516Orientation.signs box27516_4_gram6_run0 0 0 5 9 (-124495486303347) false = box27516_4_gram6_left := by decide +kernel

private def box27516_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram6_run0 0 0 5 9 (-124495486303347) true).map Grid.toRows)
private def box27516_4_gram6_right : Option (Grid 12) := box27516_4_gram6_rightRows.map Grid.ofRows
private theorem box27516_4_gram6_right_eq : splitChild? row27516Orientation.signs box27516_4_gram6_run0 0 0 5 9 (-124495486303347) true = box27516_4_gram6_right := by decide +kernel

private def box27516_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram6_left.bind (run row27516Orientation.signs 4 0xa398a983a398a953))).map Grid.toRows)
private def box27516_4_gram7_run0 : Option (Grid 12) := box27516_4_gram7_run0Rows.map Grid.ofRows
private theorem box27516_4_gram7_run0_eq : (box27516_4_gram6_left.bind (run row27516Orientation.signs 4 0xa398a983a398a953)) = box27516_4_gram7_run0 := by decide +kernel

private theorem box27516_4_gram7_run : box27516_4_gram6_left.bind (run row27516Orientation.signs 4 0xa398a983a398a953) = box27516_4_gram7_run0 :=
  box27516_4_gram7_run0_eq

private def box27516_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram7_run0 0 0 1 9 (84426888240009) false).map Grid.toRows)
private def box27516_4_gram7_left : Option (Grid 12) := box27516_4_gram7_leftRows.map Grid.ofRows
private theorem box27516_4_gram7_left_eq : splitChild? row27516Orientation.signs box27516_4_gram7_run0 0 0 1 9 (84426888240009) false = box27516_4_gram7_left := by decide +kernel

private def box27516_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram7_run0 0 0 1 9 (84426888240009) true).map Grid.toRows)
private def box27516_4_gram7_right : Option (Grid 12) := box27516_4_gram7_rightRows.map Grid.ofRows
private theorem box27516_4_gram7_right_eq : splitChild? row27516Orientation.signs box27516_4_gram7_run0 0 0 1 9 (84426888240009) true = box27516_4_gram7_right := by decide +kernel

private def box27516_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram7_left.bind (run row27516Orientation.signs 32 0x96b5657475a3756396417341612073a8a398609465b3a9838741964140317190a9706120a39863946094a0548193a983a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_4_gram8_run0 : Option (Grid 12) := box27516_4_gram8_run0Rows.map Grid.ofRows
private theorem box27516_4_gram8_run0_eq : (box27516_4_gram7_left.bind (run row27516Orientation.signs 32 0x96b5657475a3756396417341612073a8a398609465b3a9838741964140317190a9706120a39863946094a0548193a983a083706276915491439180915091964190317190)) = box27516_4_gram8_run0 := by decide +kernel

private def box27516_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram8_run0.bind (run row27516Orientation.signs 2 0x96b56574))).map Grid.toRows)
private def box27516_4_gram8_run32 : Option (Grid 12) := box27516_4_gram8_run32Rows.map Grid.ofRows
private theorem box27516_4_gram8_run32_eq : (box27516_4_gram8_run0.bind (run row27516Orientation.signs 2 0x96b56574)) = box27516_4_gram8_run32 := by decide +kernel

private theorem box27516_4_gram8_run : box27516_4_gram7_left.bind (run row27516Orientation.signs 34 0x96b5657475a3756396417341612073a8a398609465b3a9838741964140317190a9706120a39863946094a0548193a983a083706276915491439180915091964190317190) = box27516_4_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x96b5657475a3756396417341612073a8a398609465b3a9838741964140317190a9706120a39863946094a0548193a983a083706276915491439180915091964190317190 box27516_4_gram8_run0_eq (box27516_4_gram8_run32_eq)

def box27516_4_gram8 : Tree 12 := .close 34 0x96b5657475a3756396417341612073a8a398609465b3a9838741964140317190a9706120a39863946094a0548193a983a083706276915491439180915091964190317190
private theorem box27516_4_gram8_checked : box27516_4_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram8_run (by decide +kernel)

private def box27516_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram9_run0 : Option (Grid 12) := box27516_4_gram9_run0Rows.map Grid.ofRows
private theorem box27516_4_gram9_run0_eq : (box27516_4_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram9_run0 := by decide +kernel

private theorem box27516_4_gram9_run : box27516_4_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram9_run0 :=
  box27516_4_gram9_run0_eq

def box27516_4_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram9_checked : box27516_4_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram9_run (by decide +kernel)

def box27516_4_gram7 : Tree 12 := .split 4 0xa398a983a398a953 1 9 (84426888240009) box27516_4_gram8 box27516_4_gram9
private theorem box27516_4_gram7_checked : box27516_4_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram7_run box27516_4_gram7_left_eq box27516_4_gram7_right_eq box27516_4_gram8_checked box27516_4_gram9_checked

private def box27516_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram6_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_4_gram10_run0 : Option (Grid 12) := box27516_4_gram10_run0Rows.map Grid.ofRows
private theorem box27516_4_gram10_run0_eq : (box27516_4_gram6_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_4_gram10_run0 := by decide +kernel

private theorem box27516_4_gram10_run : box27516_4_gram6_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_4_gram10_run0 :=
  box27516_4_gram10_run0_eq

private def box27516_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram10_run0 0 0 1 9 (84426888240009) false).map Grid.toRows)
private def box27516_4_gram10_left : Option (Grid 12) := box27516_4_gram10_leftRows.map Grid.ofRows
private theorem box27516_4_gram10_left_eq : splitChild? row27516Orientation.signs box27516_4_gram10_run0 0 0 1 9 (84426888240009) false = box27516_4_gram10_left := by decide +kernel

private def box27516_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram10_run0 0 0 1 9 (84426888240009) true).map Grid.toRows)
private def box27516_4_gram10_right : Option (Grid 12) := box27516_4_gram10_rightRows.map Grid.ofRows
private theorem box27516_4_gram10_right_eq : splitChild? row27516Orientation.signs box27516_4_gram10_run0 0 0 1 9 (84426888240009) true = box27516_4_gram10_right := by decide +kernel

private def box27516_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram10_left.bind (run row27516Orientation.signs 32 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b37563706276919281826187419641864173417190219092708270974092306120321075a873a86394609465b3706286917691849187419641403171902160612086106394609481937062769184914391809150914091964190317190))).map Grid.toRows)
private def box27516_4_gram11_run0 : Option (Grid 12) := box27516_4_gram11_run0Rows.map Grid.ofRows
private theorem box27516_4_gram11_run0_eq : (box27516_4_gram10_left.bind (run row27516Orientation.signs 32 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b37563706276919281826187419641864173417190219092708270974092306120321075a873a86394609465b3706286917691849187419641403171902160612086106394609481937062769184914391809150914091964190317190)) = box27516_4_gram11_run0 := by decide +kernel

private def box27516_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram11_run0.bind (run row27516Orientation.signs 32 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b375637062769192818261874196418641734171902190927082709740))).map Grid.toRows)
private def box27516_4_gram11_run32 : Option (Grid 12) := box27516_4_gram11_run32Rows.map Grid.ofRows
private theorem box27516_4_gram11_run32_eq : (box27516_4_gram11_run0.bind (run row27516Orientation.signs 32 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b375637062769192818261874196418641734171902190927082709740)) = box27516_4_gram11_run32 := by decide +kernel

private def box27516_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram11_run32.bind (run row27516Orientation.signs 25 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b375637062769185619261))).map Grid.toRows)
private def box27516_4_gram11_run64 : Option (Grid 12) := box27516_4_gram11_run64Rows.map Grid.ofRows
private theorem box27516_4_gram11_run64_eq : (box27516_4_gram11_run32.bind (run row27516Orientation.signs 25 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b375637062769185619261)) = box27516_4_gram11_run64 := by decide +kernel

private theorem box27516_4_gram11_run : box27516_4_gram10_left.bind (run row27516Orientation.signs 89 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b37563706276919281826187419641864173417190219092708270974092306120321075a873a86394609465b3706286917691849187419641403171902160612086106394609481937062769184914391809150914091964190317190) = box27516_4_gram11_run64 :=
  run_from_eq row27516Orientation.signs 32 57 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b37563706276919281826187419641864173417190219092708270974092306120321075a873a86394609465b3706286917691849187419641403171902160612086106394609481937062769184914391809150914091964190317190 box27516_4_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 25 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b375637062769192818261874196418641734171902190927082709740 box27516_4_gram11_run32_eq (box27516_4_gram11_run64_eq))

def box27516_4_gram11 : Tree 12 := .close 89 0xb763b7535372b7627352753253615261326163212190762061205210321075a873a885a7609465b37563706276918561926187419641734192318621602171902190974092306120321075a873a885a76394609465b37563706276919281826187419641864173417190219092708270974092306120321075a873a86394609465b3706286917691849187419641403171902160612086106394609481937062769184914391809150914091964190317190
private theorem box27516_4_gram11_checked : box27516_4_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram11_run (by decide +kernel)

private def box27516_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram10_right.bind (run row27516Orientation.signs 32 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a9708270216097406120a3986094a0548643706276918491809187414031a4907190a970b19563946094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_4_gram12_run0 : Option (Grid 12) := box27516_4_gram12_run0Rows.map Grid.ofRows
private theorem box27516_4_gram12_run0_eq : (box27516_4_gram10_right.bind (run row27516Orientation.signs 32 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a9708270216097406120a3986094a0548643706276918491809187414031a4907190a970b19563946094a05484938193a0837062769154914391809150914091964190317190)) = box27516_4_gram12_run0 := by decide +kernel

private def box27516_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram12_run0.bind (run row27516Orientation.signs 32 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a97082702160))).map Grid.toRows)
private def box27516_4_gram12_run32 : Option (Grid 12) := box27516_4_gram12_run32Rows.map Grid.ofRows
private theorem box27516_4_gram12_run32_eq : (box27516_4_gram12_run0.bind (run row27516Orientation.signs 32 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a97082702160)) = box27516_4_gram12_run32 := by decide +kernel

private def box27516_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram12_run32.bind (run row27516Orientation.signs 19 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b2618261))).map Grid.toRows)
private def box27516_4_gram12_run64 : Option (Grid 12) := box27516_4_gram12_run64Rows.map Grid.ofRows
private theorem box27516_4_gram12_run64_eq : (box27516_4_gram12_run32.bind (run row27516Orientation.signs 19 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b2618261)) = box27516_4_gram12_run64 := by decide +kernel

private theorem box27516_4_gram12_run : box27516_4_gram10_right.bind (run row27516Orientation.signs 83 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a9708270216097406120a3986094a0548643706276918491809187414031a4907190a970b19563946094a05484938193a0837062769154914391809150914091964190317190) = box27516_4_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 51 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a9708270216097406120a3986094a0548643706276918491809187414031a4907190a970b19563946094a05484938193a0837062769154914391809150914091964190317190 box27516_4_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 19 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a97082702160 box27516_4_gram12_run32_eq (box27516_4_gram12_run64_eq))

def box27516_4_gram12 : Tree 12 := .close 83 0x21b6b296927696b5b1656574765476b365b3b7a375a354a3b2a3a273ba53b7539281b261826196418641734163419231759071902190a4709270974092306120321073a8a398a098b7a5ba956094a98370628691769187419641759071902180a9708270216097406120a3986094a0548643706276918491809187414031a4907190a970b19563946094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_4_gram12_checked : box27516_4_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram12_run (by decide +kernel)

def box27516_4_gram10 : Tree 12 := .split 1 0x8593 1 9 (84426888240009) box27516_4_gram11 box27516_4_gram12
private theorem box27516_4_gram10_checked : box27516_4_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram10_run box27516_4_gram10_left_eq box27516_4_gram10_right_eq box27516_4_gram11_checked box27516_4_gram12_checked

def box27516_4_gram6 : Tree 12 := .split 9 0x706276917190706260948193769196419031 5 9 (-124495486303347) box27516_4_gram7 box27516_4_gram10
private theorem box27516_4_gram6_checked : box27516_4_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram6_run box27516_4_gram6_left_eq box27516_4_gram6_right_eq box27516_4_gram7_checked box27516_4_gram10_checked

def box27516_4_gram4 : Tree 12 := .split 0 0x0 1 9 (72290079314146) box27516_4_gram5 box27516_4_gram6
private theorem box27516_4_gram4_checked : box27516_4_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram4_run box27516_4_gram4_left_eq box27516_4_gram4_right_eq box27516_4_gram5_checked box27516_4_gram6_checked

def box27516_4_gram2 : Tree 12 := .split 1 0x8193 5 9 (-145456575067580) box27516_4_gram3 box27516_4_gram4
private theorem box27516_4_gram2_checked : box27516_4_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram2_run box27516_4_gram2_left_eq box27516_4_gram2_right_eq box27516_4_gram3_checked box27516_4_gram4_checked

private def box27516_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram1_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_4_gram13_run0 : Option (Grid 12) := box27516_4_gram13_run0Rows.map Grid.ofRows
private theorem box27516_4_gram13_run0_eq : (box27516_4_gram1_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_4_gram13_run0 := by decide +kernel

private theorem box27516_4_gram13_run : box27516_4_gram1_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_4_gram13_run0 :=
  box27516_4_gram13_run0_eq

private def box27516_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram13_run0 0 0 1 9 (120837315017600) false).map Grid.toRows)
private def box27516_4_gram13_left : Option (Grid 12) := box27516_4_gram13_leftRows.map Grid.ofRows
private theorem box27516_4_gram13_left_eq : splitChild? row27516Orientation.signs box27516_4_gram13_run0 0 0 1 9 (120837315017600) false = box27516_4_gram13_left := by decide +kernel

private def box27516_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram13_run0 0 0 1 9 (120837315017600) true).map Grid.toRows)
private def box27516_4_gram13_right : Option (Grid 12) := box27516_4_gram13_rightRows.map Grid.ofRows
private theorem box27516_4_gram13_right_eq : splitChild? row27516Orientation.signs box27516_4_gram13_run0 0 0 1 9 (120837315017600) true = box27516_4_gram13_right := by decide +kernel

private def box27516_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram13_left.bind (run row27516Orientation.signs 6 0x609440312160819343919031))).map Grid.toRows)
private def box27516_4_gram14_run0 : Option (Grid 12) := box27516_4_gram14_run0Rows.map Grid.ofRows
private theorem box27516_4_gram14_run0_eq : (box27516_4_gram13_left.bind (run row27516Orientation.signs 6 0x609440312160819343919031)) = box27516_4_gram14_run0 := by decide +kernel

private theorem box27516_4_gram14_run : box27516_4_gram13_left.bind (run row27516Orientation.signs 6 0x609440312160819343919031) = box27516_4_gram14_run0 :=
  box27516_4_gram14_run0_eq

private def box27516_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram14_run0 0 0 5 9 (-122320845900722) false).map Grid.toRows)
private def box27516_4_gram14_left : Option (Grid 12) := box27516_4_gram14_leftRows.map Grid.ofRows
private theorem box27516_4_gram14_left_eq : splitChild? row27516Orientation.signs box27516_4_gram14_run0 0 0 5 9 (-122320845900722) false = box27516_4_gram14_left := by decide +kernel

private def box27516_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram14_run0 0 0 5 9 (-122320845900722) true).map Grid.toRows)
private def box27516_4_gram14_right : Option (Grid 12) := box27516_4_gram14_rightRows.map Grid.ofRows
private theorem box27516_4_gram14_right_eq : splitChild? row27516Orientation.signs box27516_4_gram14_run0 0 0 5 9 (-122320845900722) true = box27516_4_gram14_right := by decide +kernel

private def box27516_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram15_run0 : Option (Grid 12) := box27516_4_gram15_run0Rows.map Grid.ofRows
private theorem box27516_4_gram15_run0_eq : (box27516_4_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram15_run0 := by decide +kernel

private theorem box27516_4_gram15_run : box27516_4_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram15_run0 :=
  box27516_4_gram15_run0_eq

def box27516_4_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram15_checked : box27516_4_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram15_run (by decide +kernel)

private def box27516_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram14_right.bind (run row27516Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27516_4_gram16_run0 : Option (Grid 12) := box27516_4_gram16_run0Rows.map Grid.ofRows
private theorem box27516_4_gram16_run0_eq : (box27516_4_gram14_right.bind (run row27516Orientation.signs 1 0xb195)) = box27516_4_gram16_run0 := by decide +kernel

private theorem box27516_4_gram16_run : box27516_4_gram14_right.bind (run row27516Orientation.signs 1 0xb195) = box27516_4_gram16_run0 :=
  box27516_4_gram16_run0_eq

private def box27516_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram16_run0 0 0 1 9 (108700506091736) false).map Grid.toRows)
private def box27516_4_gram16_left : Option (Grid 12) := box27516_4_gram16_leftRows.map Grid.ofRows
private theorem box27516_4_gram16_left_eq : splitChild? row27516Orientation.signs box27516_4_gram16_run0 0 0 1 9 (108700506091736) false = box27516_4_gram16_left := by decide +kernel

private def box27516_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_4_gram16_run0 0 0 1 9 (108700506091736) true).map Grid.toRows)
private def box27516_4_gram16_right : Option (Grid 12) := box27516_4_gram16_rightRows.map Grid.ofRows
private theorem box27516_4_gram16_right_eq : splitChild? row27516Orientation.signs box27516_4_gram16_run0 0 0 1 9 (108700506091736) true = box27516_4_gram16_right := by decide +kernel

private def box27516_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram16_left.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b660947062869176918591849180915431403171902160b21086b9b895b09563947194b0946094a05484938193a083b4537062b891769185915491439180915091964190317190))).map Grid.toRows)
private def box27516_4_gram17_run0 : Option (Grid 12) := box27516_4_gram17_run0Rows.map Grid.ofRows
private theorem box27516_4_gram17_run0_eq : (box27516_4_gram16_left.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b660947062869176918591849180915431403171902160b21086b9b895b09563947194b0946094a05484938193a083b4537062b891769185915491439180915091964190317190)) = box27516_4_gram17_run0 := by decide +kernel

private def box27516_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram17_run0.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b6609470628691))).map Grid.toRows)
private def box27516_4_gram17_run32 : Option (Grid 12) := box27516_4_gram17_run32Rows.map Grid.ofRows
private theorem box27516_4_gram17_run32_eq : (box27516_4_gram17_run0.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b6609470628691)) = box27516_4_gram17_run32 := by decide +kernel

private def box27516_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram17_run32.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691))).map Grid.toRows)
private def box27516_4_gram17_run64 : Option (Grid 12) := box27516_4_gram17_run64Rows.map Grid.ofRows
private theorem box27516_4_gram17_run64_eq : (box27516_4_gram17_run32.bind (run row27516Orientation.signs 32 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691)) = box27516_4_gram17_run64 := by decide +kernel

private def box27516_4_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram17_run64.bind (run row27516Orientation.signs 6 0x3210329792b6219696b56574))).map Grid.toRows)
private def box27516_4_gram17_run96 : Option (Grid 12) := box27516_4_gram17_run96Rows.map Grid.ofRows
private theorem box27516_4_gram17_run96_eq : (box27516_4_gram17_run64.bind (run row27516Orientation.signs 6 0x3210329792b6219696b56574)) = box27516_4_gram17_run96 := by decide +kernel

private theorem box27516_4_gram17_run : box27516_4_gram16_left.bind (run row27516Orientation.signs 102 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b660947062869176918591849180915431403171902160b21086b9b895b09563947194b0946094a05484938193a083b4537062b891769185915491439180915091964190317190) = box27516_4_gram17_run96 :=
  run_from_eq row27516Orientation.signs 32 70 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b660947062869176918591849180915431403171902160b21086b9b895b09563947194b0946094a05484938193a083b4537062b891769185915491439180915091964190317190 box27516_4_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 38 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b6609470628691 box27516_4_gram17_run32_eq (run_from_eq row27516Orientation.signs 32 6 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691 box27516_4_gram17_run64_eq (box27516_4_gram17_run96_eq)))

def box27516_4_gram17 : Tree 12 := .close 102 0x3210329792b6219696b565746174926476b365b375a3b273b763b75396726372b76276919281b26182617341923142317190219082708620321075a873a8a39885a792b66174a98370627691b26187419231602171902180a9708270b7409740754092308230321075a8a39870627691874171902180a9708270a940974087408230321042b660947062869176918591849180915431403171902160b21086b9b895b09563947194b0946094a05484938193a083b4537062b891769185915491439180915091964190317190
private theorem box27516_4_gram17_checked : box27516_4_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_4_gram17_run (by decide +kernel)

private def box27516_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram18_run0 : Option (Grid 12) := box27516_4_gram18_run0Rows.map Grid.ofRows
private theorem box27516_4_gram18_run0_eq : (box27516_4_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram18_run0 := by decide +kernel

private theorem box27516_4_gram18_run : box27516_4_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram18_run0 :=
  box27516_4_gram18_run0_eq

def box27516_4_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram18_checked : box27516_4_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram18_run (by decide +kernel)

def box27516_4_gram16 : Tree 12 := .split 1 0xb195 1 9 (108700506091736) box27516_4_gram17 box27516_4_gram18
private theorem box27516_4_gram16_checked : box27516_4_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram16_run box27516_4_gram16_left_eq box27516_4_gram16_right_eq box27516_4_gram17_checked box27516_4_gram18_checked

def box27516_4_gram14 : Tree 12 := .split 6 0x609440312160819343919031 5 9 (-122320845900722) box27516_4_gram15 box27516_4_gram16
private theorem box27516_4_gram14_checked : box27516_4_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram14_run box27516_4_gram14_left_eq box27516_4_gram14_right_eq box27516_4_gram15_checked box27516_4_gram16_checked

private def box27516_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_4_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_4_gram19_run0 : Option (Grid 12) := box27516_4_gram19_run0Rows.map Grid.ofRows
private theorem box27516_4_gram19_run0_eq : (box27516_4_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_4_gram19_run0 := by decide +kernel

private theorem box27516_4_gram19_run : box27516_4_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_4_gram19_run0 :=
  box27516_4_gram19_run0_eq

def box27516_4_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_4_gram19_checked : box27516_4_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_4_gram19_run (by decide +kernel)

def box27516_4_gram13 : Tree 12 := .split 1 0x96b1 1 9 (120837315017600) box27516_4_gram14 box27516_4_gram19
private theorem box27516_4_gram13_checked : box27516_4_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram13_run box27516_4_gram13_left_eq box27516_4_gram13_right_eq box27516_4_gram14_checked box27516_4_gram19_checked

def box27516_4_gram1 : Tree 12 := .split 0 0x0 1 9 (96563697165873) box27516_4_gram2 box27516_4_gram13
theorem box27516_4_gram1_checked : box27516_4_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_4_gram1_run box27516_4_gram1_left_eq box27516_4_gram1_right_eq box27516_4_gram2_checked box27516_4_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
