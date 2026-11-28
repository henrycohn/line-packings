module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box06.Bounds

/-! # Gram checks for row 27516 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_6_gram1_run : box27516_6_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram0_left

private def box27516_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram0_left 0 0 1 9 (97016891075447) false).map Grid.toRows)
private def box27516_6_gram1_left : Option (Grid 12) := box27516_6_gram1_leftRows.map Grid.ofRows
private theorem box27516_6_gram1_left_eq : splitChild? row27516Orientation.signs box27516_6_gram0_left 0 0 1 9 (97016891075447) false = box27516_6_gram1_left := by decide +kernel

private def box27516_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram0_left 0 0 1 9 (97016891075447) true).map Grid.toRows)
private def box27516_6_gram1_right : Option (Grid 12) := box27516_6_gram1_rightRows.map Grid.ofRows
private theorem box27516_6_gram1_right_eq : splitChild? row27516Orientation.signs box27516_6_gram0_left 0 0 1 9 (97016891075447) true = box27516_6_gram1_right := by decide +kernel

private def box27516_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram1_left.bind (run row27516Orientation.signs 2 0x71948193))).map Grid.toRows)
private def box27516_6_gram2_run0 : Option (Grid 12) := box27516_6_gram2_run0Rows.map Grid.ofRows
private theorem box27516_6_gram2_run0_eq : (box27516_6_gram1_left.bind (run row27516Orientation.signs 2 0x71948193)) = box27516_6_gram2_run0 := by decide +kernel

private theorem box27516_6_gram2_run : box27516_6_gram1_left.bind (run row27516Orientation.signs 2 0x71948193) = box27516_6_gram2_run0 :=
  box27516_6_gram2_run0_eq

private def box27516_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram2_run0 0 0 5 9 (-144761401815430) false).map Grid.toRows)
private def box27516_6_gram2_left : Option (Grid 12) := box27516_6_gram2_leftRows.map Grid.ofRows
private theorem box27516_6_gram2_left_eq : splitChild? row27516Orientation.signs box27516_6_gram2_run0 0 0 5 9 (-144761401815430) false = box27516_6_gram2_left := by decide +kernel

private def box27516_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram2_run0 0 0 5 9 (-144761401815430) true).map Grid.toRows)
private def box27516_6_gram2_right : Option (Grid 12) := box27516_6_gram2_rightRows.map Grid.ofRows
private theorem box27516_6_gram2_right_eq : splitChild? row27516Orientation.signs box27516_6_gram2_run0 0 0 5 9 (-144761401815430) true = box27516_6_gram2_right := by decide +kernel

private def box27516_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram2_left.bind (run row27516Orientation.signs 32 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8a398a19891a5ba95b895859463946094b764a983b45370628741903176409510a39891a560949184965485938493a983504140319510a398a1984395a9535491))).map Grid.toRows)
private def box27516_6_gram3_run0 : Option (Grid 12) := box27516_6_gram3_run0Rows.map Grid.ofRows
private theorem box27516_6_gram3_run0_eq : (box27516_6_gram2_left.bind (run row27516Orientation.signs 32 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8a398a19891a5ba95b895859463946094b764a983b45370628741903176409510a39891a560949184965485938493a983504140319510a398a1984395a9535491)) = box27516_6_gram3_run0 := by decide +kernel

private def box27516_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram3_run0.bind (run row27516Orientation.signs 32 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8))).map Grid.toRows)
private def box27516_6_gram3_run32 : Option (Grid 12) := box27516_6_gram3_run32Rows.map Grid.ofRows
private theorem box27516_6_gram3_run32_eq : (box27516_6_gram3_run0.bind (run row27516Orientation.signs 32 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8)) = box27516_6_gram3_run32 := by decide +kernel

private def box27516_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram3_run32.bind (run row27516Orientation.signs 9 0xa3b6b3a6ba95a97575946394a67497649654))).map Grid.toRows)
private def box27516_6_gram3_run64 : Option (Grid 12) := box27516_6_gram3_run64Rows.map Grid.ofRows
private theorem box27516_6_gram3_run64_eq : (box27516_6_gram3_run32.bind (run row27516Orientation.signs 9 0xa3b6b3a6ba95a97575946394a67497649654)) = box27516_6_gram3_run64 := by decide +kernel

private theorem box27516_6_gram3_run : box27516_6_gram2_left.bind (run row27516Orientation.signs 73 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8a398a19891a5ba95b895859463946094b764a983b45370628741903176409510a39891a560949184965485938493a983504140319510a398a1984395a9535491) = box27516_6_gram3_run64 :=
  run_from_eq row27516Orientation.signs 32 41 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8a398a19891a5ba95b895859463946094b764a983b45370628741903176409510a39891a560949184965485938493a983504140319510a398a1984395a9535491 box27516_6_gram3_run0_eq (run_from_eq row27516Orientation.signs 32 9 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8 box27516_6_gram3_run32_eq (box27516_6_gram3_run64_eq))

def box27516_6_gram3 : Tree 12 := .close 73 0xa3b6b3a6ba95a97575946394a674976496547654a6b375a3a493a983a673a470951065b9a39896b56574735476b365b3b7a375a3a493a983a083706254918091a051734190317190764071409510b7a875a8a398a19891a5ba95b895859463946094b764a983b45370628741903176409510a39891a560949184965485938493a983504140319510a398a1984395a9535491
private theorem box27516_6_gram3_checked : box27516_6_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram3_run (by decide +kernel)

private theorem box27516_6_gram4_run : box27516_6_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram2_right

private def box27516_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram2_right 0 0 1 9 (73415679885159) false).map Grid.toRows)
private def box27516_6_gram4_left : Option (Grid 12) := box27516_6_gram4_leftRows.map Grid.ofRows
private theorem box27516_6_gram4_left_eq : splitChild? row27516Orientation.signs box27516_6_gram2_right 0 0 1 9 (73415679885159) false = box27516_6_gram4_left := by decide +kernel

private def box27516_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram2_right 0 0 1 9 (73415679885159) true).map Grid.toRows)
private def box27516_6_gram4_right : Option (Grid 12) := box27516_6_gram4_rightRows.map Grid.ofRows
private theorem box27516_6_gram4_right_eq : splitChild? row27516Orientation.signs box27516_6_gram2_right 0 0 1 9 (73415679885159) true = box27516_6_gram4_right := by decide +kernel

private def box27516_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b763756370627691439185619261826187419641864173417190219092708270974092306120321063946094918465b38493706286917691964140317190216061208610639481947194609443918091409196419041))).map Grid.toRows)
private def box27516_6_gram5_run0 : Option (Grid 12) := box27516_6_gram5_run0Rows.map Grid.ofRows
private theorem box27516_6_gram5_run0_eq : (box27516_6_gram4_left.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b763756370627691439185619261826187419641864173417190219092708270974092306120321063946094918465b38493706286917691964140317190216061208610639481947194609443918091409196419041)) = box27516_6_gram5_run0 := by decide +kernel

private def box27516_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram5_run0.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b7637563706276914391856192618261874196418641))).map Grid.toRows)
private def box27516_6_gram5_run32 : Option (Grid 12) := box27516_6_gram5_run32Rows.map Grid.ofRows
private theorem box27516_6_gram5_run32_eq : (box27516_6_gram5_run0.bind (run row27516Orientation.signs 32 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b7637563706276914391856192618261874196418641)) = box27516_6_gram5_run32 := by decide +kernel

private def box27516_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram5_run32.bind (run row27516Orientation.signs 3 0x75a885a787a5))).map Grid.toRows)
private def box27516_6_gram5_run64 : Option (Grid 12) := box27516_6_gram5_run64Rows.map Grid.ofRows
private theorem box27516_6_gram5_run64_eq : (box27516_6_gram5_run32.bind (run row27516Orientation.signs 3 0x75a885a787a5)) = box27516_6_gram5_run64 := by decide +kernel

private theorem box27516_6_gram5_run : box27516_6_gram4_left.bind (run row27516Orientation.signs 67 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b763756370627691439185619261826187419641864173417190219092708270974092306120321063946094918465b38493706286917691964140317190216061208610639481947194609443918091409196419041) = box27516_6_gram5_run64 :=
  run_from_eq row27516Orientation.signs 32 35 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b763756370627691439185619261826187419641864173417190219092708270974092306120321063946094918465b38493706286917691964140317190216061208610639481947194609443918091409196419041 box27516_6_gram5_run0_eq (run_from_eq row27516Orientation.signs 32 3 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b7637563706276914391856192618261874196418641 box27516_6_gram5_run32_eq (box27516_6_gram5_run64_eq))

def box27516_6_gram5 : Tree 12 := .close 67 0x75a885a787a575b3b763b75385615361874173418621632171902190974092306120321075a873a885a76394609465b3b763756370627691439185619261826187419641864173417190219092708270974092306120321063946094918465b38493706286917691964140317190216061208610639481947194609443918091409196419041
private theorem box27516_6_gram5_checked : box27516_6_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram5_run (by decide +kernel)

private def box27516_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031))).map Grid.toRows)
private def box27516_6_gram6_run0 : Option (Grid 12) := box27516_6_gram6_run0Rows.map Grid.ofRows
private theorem box27516_6_gram6_run0_eq : (box27516_6_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031)) = box27516_6_gram6_run0 := by decide +kernel

private theorem box27516_6_gram6_run : box27516_6_gram4_right.bind (run row27516Orientation.signs 5 0x70627691609496419031) = box27516_6_gram6_run0 :=
  box27516_6_gram6_run0_eq

private def box27516_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram6_run0 0 0 5 9 (-124334970044614) false).map Grid.toRows)
private def box27516_6_gram6_left : Option (Grid 12) := box27516_6_gram6_leftRows.map Grid.ofRows
private theorem box27516_6_gram6_left_eq : splitChild? row27516Orientation.signs box27516_6_gram6_run0 0 0 5 9 (-124334970044614) false = box27516_6_gram6_left := by decide +kernel

private def box27516_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram6_run0 0 0 5 9 (-124334970044614) true).map Grid.toRows)
private def box27516_6_gram6_right : Option (Grid 12) := box27516_6_gram6_rightRows.map Grid.ofRows
private theorem box27516_6_gram6_right_eq : splitChild? row27516Orientation.signs box27516_6_gram6_run0 0 0 5 9 (-124334970044614) true = box27516_6_gram6_right := by decide +kernel

private def box27516_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram6_left.bind (run row27516Orientation.signs 21 0x706276917190a398a983706276917190a398a983a398a983a398b895b195609496548593a95385915491))).map Grid.toRows)
private def box27516_6_gram7_run0 : Option (Grid 12) := box27516_6_gram7_run0Rows.map Grid.ofRows
private theorem box27516_6_gram7_run0_eq : (box27516_6_gram6_left.bind (run row27516Orientation.signs 21 0x706276917190a398a983706276917190a398a983a398a983a398b895b195609496548593a95385915491)) = box27516_6_gram7_run0 := by decide +kernel

private theorem box27516_6_gram7_run : box27516_6_gram6_left.bind (run row27516Orientation.signs 21 0x706276917190a398a983706276917190a398a983a398a983a398b895b195609496548593a95385915491) = box27516_6_gram7_run0 :=
  box27516_6_gram7_run0_eq

private def box27516_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram7_run0 0 0 1 9 (85216285480303) false).map Grid.toRows)
private def box27516_6_gram7_left : Option (Grid 12) := box27516_6_gram7_leftRows.map Grid.ofRows
private theorem box27516_6_gram7_left_eq : splitChild? row27516Orientation.signs box27516_6_gram7_run0 0 0 1 9 (85216285480303) false = box27516_6_gram7_left := by decide +kernel

private def box27516_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram7_run0 0 0 1 9 (85216285480303) true).map Grid.toRows)
private def box27516_6_gram7_right : Option (Grid 12) := box27516_6_gram7_rightRows.map Grid.ofRows
private theorem box27516_6_gram7_right_eq : splitChild? row27516Orientation.signs box27516_6_gram7_run0 0 0 1 9 (85216285480303) true = box27516_6_gram7_right := by decide +kernel

private def box27516_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram7_left.bind (run row27516Orientation.signs 32 0x95b696b5657465b375a396417341612073a8a39863946094756465b3a98376918741964140317190a97065b9a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190))).map Grid.toRows)
private def box27516_6_gram8_run0 : Option (Grid 12) := box27516_6_gram8_run0Rows.map Grid.ofRows
private theorem box27516_6_gram8_run0_eq : (box27516_6_gram7_left.bind (run row27516Orientation.signs 32 0x95b696b5657465b375a396417341612073a8a39863946094756465b3a98376918741964140317190a97065b9a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190)) = box27516_6_gram8_run0 := by decide +kernel

private def box27516_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram8_run0.bind (run row27516Orientation.signs 8 0x95b696b5657465b375a3964173416120))).map Grid.toRows)
private def box27516_6_gram8_run32 : Option (Grid 12) := box27516_6_gram8_run32Rows.map Grid.ofRows
private theorem box27516_6_gram8_run32_eq : (box27516_6_gram8_run0.bind (run row27516Orientation.signs 8 0x95b696b5657465b375a3964173416120)) = box27516_6_gram8_run32 := by decide +kernel

private theorem box27516_6_gram8_run : box27516_6_gram7_left.bind (run row27516Orientation.signs 40 0x95b696b5657465b375a396417341612073a8a39863946094756465b3a98376918741964140317190a97065b9a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190) = box27516_6_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0x95b696b5657465b375a396417341612073a8a39863946094756465b3a98376918741964140317190a97065b9a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190 box27516_6_gram8_run0_eq (box27516_6_gram8_run32_eq)

def box27516_6_gram8 : Tree 12 := .close 40 0x95b696b5657465b375a396417341612073a8a39863946094756465b3a98376918741964140317190a97065b9a3b8ba9563946174a0548193a983a0837062b89176915491439180915091964190317190
private theorem box27516_6_gram8_checked : box27516_6_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram8_run (by decide +kernel)

private def box27516_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram9_run0 : Option (Grid 12) := box27516_6_gram9_run0Rows.map Grid.ofRows
private theorem box27516_6_gram9_run0_eq : (box27516_6_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram9_run0 := by decide +kernel

private theorem box27516_6_gram9_run : box27516_6_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram9_run0 :=
  box27516_6_gram9_run0_eq

def box27516_6_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram9_checked : box27516_6_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram9_run (by decide +kernel)

def box27516_6_gram7 : Tree 12 := .split 21 0x706276917190a398a983706276917190a398a983a398a983a398b895b195609496548593a95385915491 1 9 (85216285480303) box27516_6_gram8 box27516_6_gram9
private theorem box27516_6_gram7_checked : box27516_6_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram7_run box27516_6_gram7_left_eq box27516_6_gram7_right_eq box27516_6_gram8_checked box27516_6_gram9_checked

private theorem box27516_6_gram10_run : box27516_6_gram6_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram6_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram6_right

private def box27516_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram6_right 0 0 1 9 (85216285480303) false).map Grid.toRows)
private def box27516_6_gram10_left : Option (Grid 12) := box27516_6_gram10_leftRows.map Grid.ofRows
private theorem box27516_6_gram10_left_eq : splitChild? row27516Orientation.signs box27516_6_gram6_right 0 0 1 9 (85216285480303) false = box27516_6_gram10_left := by decide +kernel

private def box27516_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram6_right 0 0 1 9 (85216285480303) true).map Grid.toRows)
private def box27516_6_gram10_right : Option (Grid 12) := box27516_6_gram10_rightRows.map Grid.ofRows
private theorem box27516_6_gram10_right_eq : splitChild? row27516Orientation.signs box27516_6_gram6_right 0 0 1 9 (85216285480303) true = box27516_6_gram10_right := by decide +kernel

private def box27516_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram10_left.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a9709270827097409230612032106394609470628691769184918091874196414031719021606120861071946094a0548193a0835491439180915091409196419031))).map Grid.toRows)
private def box27516_6_gram11_run0 : Option (Grid 12) := box27516_6_gram11_run0Rows.map Grid.ofRows
private theorem box27516_6_gram11_run0_eq : (box27516_6_gram10_left.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a9709270827097409230612032106394609470628691769184918091874196414031719021606120861071946094a0548193a0835491439180915091409196419031)) = box27516_6_gram11_run0 := by decide +kernel

private def box27516_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram11_run0.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a970))).map Grid.toRows)
private def box27516_6_gram11_run32 : Option (Grid 12) := box27516_6_gram11_run32Rows.map Grid.ofRows
private theorem box27516_6_gram11_run32_eq : (box27516_6_gram11_run0.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a970)) = box27516_6_gram11_run32 := by decide +kernel

private def box27516_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram11_run32.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563))).map Grid.toRows)
private def box27516_6_gram11_run64 : Option (Grid 12) := box27516_6_gram11_run64Rows.map Grid.ofRows
private theorem box27516_6_gram11_run64_eq : (box27516_6_gram11_run32.bind (run row27516Orientation.signs 32 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563)) = box27516_6_gram11_run64 := by decide +kernel

private def box27516_6_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram11_run64.bind (run row27516Orientation.signs 3 0xba73b763ba53))).map Grid.toRows)
private def box27516_6_gram11_run96 : Option (Grid 12) := box27516_6_gram11_run96Rows.map Grid.ofRows
private theorem box27516_6_gram11_run96_eq : (box27516_6_gram11_run64.bind (run row27516Orientation.signs 3 0xba73b763ba53)) = box27516_6_gram11_run96 := by decide +kernel

private theorem box27516_6_gram11_run : box27516_6_gram10_left.bind (run row27516Orientation.signs 99 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a9709270827097409230612032106394609470628691769184918091874196414031719021606120861071946094a0548193a0835491439180915091409196419031) = box27516_6_gram11_run96 :=
  run_from_eq row27516Orientation.signs 32 67 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a9709270827097409230612032106394609470628691769184918091874196414031719021606120861071946094a0548193a0835491439180915091409196419031 box27516_6_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 35 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a970 box27516_6_gram11_run32_eq (run_from_eq row27516Orientation.signs 32 3 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563 box27516_6_gram11_run64_eq (box27516_6_gram11_run96_eq)))

def box27516_6_gram11 : Tree 12 := .close 99 0xba73b763ba53b753b7625361b26163212190321075a873a8a398a98385619261874173419231862171902190a9709740923061203210a398a098609465b3a983a073b7637563706276919281826196417341862171902190a9709270974092306120321073a8a398b16563946094a05465b3706276918261874196418641a49071902190a9709270827097409230612032106394609470628691769184918091874196414031719021606120861071946094a0548193a0835491439180915091409196419031
private theorem box27516_6_gram11_checked : box27516_6_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram11_run (by decide +kernel)

private def box27516_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram10_right.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a983706286917691874196417190a970216097406120a3986094a0548643706276914031a4907190a97063946094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_6_gram12_run0 : Option (Grid 12) := box27516_6_gram12_run0Rows.map Grid.ofRows
private theorem box27516_6_gram12_run0_eq : (box27516_6_gram10_right.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a983706286917691874196417190a970216097406120a3986094a0548643706276914031a4907190a97063946094a05484938193a0837062769154914391809150914091964190317190)) = box27516_6_gram12_run0 := by decide +kernel

private def box27516_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram12_run0.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a9837062869176918741))).map Grid.toRows)
private def box27516_6_gram12_run32 : Option (Grid 12) := box27516_6_gram12_run32Rows.map Grid.ofRows
private theorem box27516_6_gram12_run32_eq : (box27516_6_gram12_run0.bind (run row27516Orientation.signs 32 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a9837062869176918741)) = box27516_6_gram12_run32 := by decide +kernel

private def box27516_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram12_run32.bind (run row27516Orientation.signs 23 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba95))).map Grid.toRows)
private def box27516_6_gram12_run64 : Option (Grid 12) := box27516_6_gram12_run64Rows.map Grid.ofRows
private theorem box27516_6_gram12_run64_eq : (box27516_6_gram12_run32.bind (run row27516Orientation.signs 23 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba95)) = box27516_6_gram12_run64 := by decide +kernel

private theorem box27516_6_gram12_run : box27516_6_gram10_right.bind (run row27516Orientation.signs 87 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a983706286917691874196417190a970216097406120a3986094a0548643706276914031a4907190a97063946094a05484938193a0837062769154914391809150914091964190317190) = box27516_6_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 55 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a983706286917691874196417190a970216097406120a3986094a0548643706276914031a4907190a97063946094a05484938193a0837062769154914391809150914091964190317190 box27516_6_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 23 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a9837062869176918741 box27516_6_gram12_run32_eq (box27516_6_gram12_run64_eq))

def box27516_6_gram12 : Tree 12 := .close 87 0xa6b3ba73a673b76376536352b79152613261a6417341634171902190923061205210321065b973a8a3985097ba956394609475a3a9837062769192818261874196418641734171902190a970a47092708270974092306120321073a8a398a198a0986094a983706286917691874196417190a970216097406120a3986094a0548643706276914031a4907190a97063946094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_6_gram12_checked : box27516_6_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram12_run (by decide +kernel)

def box27516_6_gram10 : Tree 12 := .split 0 0x0 1 9 (85216285480303) box27516_6_gram11 box27516_6_gram12
private theorem box27516_6_gram10_checked : box27516_6_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram10_run box27516_6_gram10_left_eq box27516_6_gram10_right_eq box27516_6_gram11_checked box27516_6_gram12_checked

def box27516_6_gram6 : Tree 12 := .split 5 0x70627691609496419031 5 9 (-124334970044614) box27516_6_gram7 box27516_6_gram10
private theorem box27516_6_gram6_checked : box27516_6_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram6_run box27516_6_gram6_left_eq box27516_6_gram6_right_eq box27516_6_gram7_checked box27516_6_gram10_checked

def box27516_6_gram4 : Tree 12 := .split 0 0x0 1 9 (73415679885159) box27516_6_gram5 box27516_6_gram6
private theorem box27516_6_gram4_checked : box27516_6_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram4_run box27516_6_gram4_left_eq box27516_6_gram4_right_eq box27516_6_gram5_checked box27516_6_gram6_checked

def box27516_6_gram2 : Tree 12 := .split 2 0x71948193 5 9 (-144761401815430) box27516_6_gram3 box27516_6_gram4
private theorem box27516_6_gram2_checked : box27516_6_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram2_run box27516_6_gram2_left_eq box27516_6_gram2_right_eq box27516_6_gram3_checked box27516_6_gram4_checked

private def box27516_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram1_right.bind (run row27516Orientation.signs 2 0xb09396b1))).map Grid.toRows)
private def box27516_6_gram13_run0 : Option (Grid 12) := box27516_6_gram13_run0Rows.map Grid.ofRows
private theorem box27516_6_gram13_run0_eq : (box27516_6_gram1_right.bind (run row27516Orientation.signs 2 0xb09396b1)) = box27516_6_gram13_run0 := by decide +kernel

private theorem box27516_6_gram13_run : box27516_6_gram1_right.bind (run row27516Orientation.signs 2 0xb09396b1) = box27516_6_gram13_run0 :=
  box27516_6_gram13_run0_eq

private def box27516_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram13_run0 0 0 1 9 (120618102265735) false).map Grid.toRows)
private def box27516_6_gram13_left : Option (Grid 12) := box27516_6_gram13_leftRows.map Grid.ofRows
private theorem box27516_6_gram13_left_eq : splitChild? row27516Orientation.signs box27516_6_gram13_run0 0 0 1 9 (120618102265735) false = box27516_6_gram13_left := by decide +kernel

private def box27516_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram13_run0 0 0 1 9 (120618102265735) true).map Grid.toRows)
private def box27516_6_gram13_right : Option (Grid 12) := box27516_6_gram13_rightRows.map Grid.ofRows
private theorem box27516_6_gram13_right_eq : splitChild? row27516Orientation.signs box27516_6_gram13_run0 0 0 1 9 (120618102265735) true = box27516_6_gram13_right := by decide +kernel

private def box27516_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram13_left.bind (run row27516Orientation.signs 5 0x40312160609481934391))).map Grid.toRows)
private def box27516_6_gram14_run0 : Option (Grid 12) := box27516_6_gram14_run0Rows.map Grid.ofRows
private theorem box27516_6_gram14_run0_eq : (box27516_6_gram13_left.bind (run row27516Orientation.signs 5 0x40312160609481934391)) = box27516_6_gram14_run0 := by decide +kernel

private theorem box27516_6_gram14_run : box27516_6_gram13_left.bind (run row27516Orientation.signs 5 0x40312160609481934391) = box27516_6_gram14_run0 :=
  box27516_6_gram14_run0_eq

private def box27516_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram14_run0 0 0 5 9 (-121610791854999) false).map Grid.toRows)
private def box27516_6_gram14_left : Option (Grid 12) := box27516_6_gram14_leftRows.map Grid.ofRows
private theorem box27516_6_gram14_left_eq : splitChild? row27516Orientation.signs box27516_6_gram14_run0 0 0 5 9 (-121610791854999) false = box27516_6_gram14_left := by decide +kernel

private def box27516_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram14_run0 0 0 5 9 (-121610791854999) true).map Grid.toRows)
private def box27516_6_gram14_right : Option (Grid 12) := box27516_6_gram14_rightRows.map Grid.ofRows
private theorem box27516_6_gram14_right_eq : splitChild? row27516Orientation.signs box27516_6_gram14_run0 0 0 5 9 (-121610791854999) true = box27516_6_gram14_right := by decide +kernel

private def box27516_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram15_run0 : Option (Grid 12) := box27516_6_gram15_run0Rows.map Grid.ofRows
private theorem box27516_6_gram15_run0_eq : (box27516_6_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram15_run0 := by decide +kernel

private theorem box27516_6_gram15_run : box27516_6_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram15_run0 :=
  box27516_6_gram15_run0_eq

def box27516_6_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram15_checked : box27516_6_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram15_run (by decide +kernel)

private def box27516_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195))).map Grid.toRows)
private def box27516_6_gram16_run0 : Option (Grid 12) := box27516_6_gram16_run0Rows.map Grid.ofRows
private theorem box27516_6_gram16_run0_eq : (box27516_6_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195)) = box27516_6_gram16_run0 := by decide +kernel

private theorem box27516_6_gram16_run : box27516_6_gram14_right.bind (run row27516Orientation.signs 2 0xb031b195) = box27516_6_gram16_run0 :=
  box27516_6_gram16_run0_eq

private def box27516_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram16_run0 0 0 1 9 (108817496670591) false).map Grid.toRows)
private def box27516_6_gram16_left : Option (Grid 12) := box27516_6_gram16_leftRows.map Grid.ofRows
private theorem box27516_6_gram16_left_eq : splitChild? row27516Orientation.signs box27516_6_gram16_run0 0 0 1 9 (108817496670591) false = box27516_6_gram16_left := by decide +kernel

private def box27516_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram16_run0 0 0 1 9 (108817496670591) true).map Grid.toRows)
private def box27516_6_gram16_right : Option (Grid 12) := box27516_6_gram16_rightRows.map Grid.ofRows
private theorem box27516_6_gram16_right_eq : splitChild? row27516Orientation.signs box27516_6_gram16_run0 0 0 1 9 (108817496670591) true = box27516_6_gram16_right := by decide +kernel

private def box27516_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram16_left.bind (run row27516Orientation.signs 32 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691b48171902160974042b6b895609496547062769185918491b481543140317190b210b895b09571946094849381937062b8917691859154914391509196419031))).map Grid.toRows)
private def box27516_6_gram17_run0 : Option (Grid 12) := box27516_6_gram17_run0Rows.map Grid.ofRows
private theorem box27516_6_gram17_run0_eq : (box27516_6_gram16_left.bind (run row27516Orientation.signs 32 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691b48171902160974042b6b895609496547062769185918491b481543140317190b210b895b09571946094849381937062b8917691859154914391509196419031)) = box27516_6_gram17_run0 := by decide +kernel

private def box27516_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram17_run0.bind (run row27516Orientation.signs 22 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691))).map Grid.toRows)
private def box27516_6_gram17_run32 : Option (Grid 12) := box27516_6_gram17_run32Rows.map Grid.ofRows
private theorem box27516_6_gram17_run32_eq : (box27516_6_gram17_run0.bind (run row27516Orientation.signs 22 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691)) = box27516_6_gram17_run32 := by decide +kernel

private theorem box27516_6_gram17_run : box27516_6_gram16_left.bind (run row27516Orientation.signs 54 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691b48171902160974042b6b895609496547062769185918491b481543140317190b210b895b09571946094849381937062b8917691859154914391509196419031) = box27516_6_gram17_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691b48171902160974042b6b895609496547062769185918491b481543140317190b210b895b09571946094849381937062b8917691859154914391509196419031 box27516_6_gram17_run0_eq (box27516_6_gram17_run32_eq)

def box27516_6_gram17 : Tree 12 := .close 54 0x61206094967276919231719021909740321092747062769192317190219097409230321042b6927470627691b48171902160974042b6b895609496547062769185918491b481543140317190b210b895b09571946094849381937062b8917691859154914391509196419031
private theorem box27516_6_gram17_checked : box27516_6_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram17_run (by decide +kernel)

private def box27516_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram18_run0 : Option (Grid 12) := box27516_6_gram18_run0Rows.map Grid.ofRows
private theorem box27516_6_gram18_run0_eq : (box27516_6_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram18_run0 := by decide +kernel

private theorem box27516_6_gram18_run : box27516_6_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram18_run0 :=
  box27516_6_gram18_run0_eq

def box27516_6_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram18_checked : box27516_6_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram18_run (by decide +kernel)

def box27516_6_gram16 : Tree 12 := .split 2 0xb031b195 1 9 (108817496670591) box27516_6_gram17 box27516_6_gram18
private theorem box27516_6_gram16_checked : box27516_6_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram16_run box27516_6_gram16_left_eq box27516_6_gram16_right_eq box27516_6_gram17_checked box27516_6_gram18_checked

def box27516_6_gram14 : Tree 12 := .split 5 0x40312160609481934391 5 9 (-121610791854999) box27516_6_gram15 box27516_6_gram16
private theorem box27516_6_gram14_checked : box27516_6_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram14_run box27516_6_gram14_left_eq box27516_6_gram14_right_eq box27516_6_gram15_checked box27516_6_gram16_checked

private def box27516_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram19_run0 : Option (Grid 12) := box27516_6_gram19_run0Rows.map Grid.ofRows
private theorem box27516_6_gram19_run0_eq : (box27516_6_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram19_run0 := by decide +kernel

private theorem box27516_6_gram19_run : box27516_6_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram19_run0 :=
  box27516_6_gram19_run0_eq

def box27516_6_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram19_checked : box27516_6_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram19_run (by decide +kernel)

def box27516_6_gram13 : Tree 12 := .split 2 0xb09396b1 1 9 (120618102265735) box27516_6_gram14 box27516_6_gram19
private theorem box27516_6_gram13_checked : box27516_6_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram13_run box27516_6_gram13_left_eq box27516_6_gram13_right_eq box27516_6_gram14_checked box27516_6_gram19_checked

def box27516_6_gram1 : Tree 12 := .split 0 0x0 1 9 (97016891075447) box27516_6_gram2 box27516_6_gram13
theorem box27516_6_gram1_checked : box27516_6_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram1_run box27516_6_gram1_left_eq box27516_6_gram1_right_eq box27516_6_gram2_checked box27516_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
