module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram57_left.bind (run row30493Orientation.signs 16 0x5061743043104392876261527632703242314031765031208653215363525032))).map Grid.toRows)
private def box30493_14_gram58_run0 : Option (Grid 12) := box30493_14_gram58_run0Rows.map Grid.ofRows
private theorem box30493_14_gram58_run0_eq : (box30493_14_gram57_left.bind (run row30493Orientation.signs 16 0x5061743043104392876261527632703242314031765031208653215363525032)) = box30493_14_gram58_run0 := by decide +kernel

private theorem box30493_14_gram58_run : box30493_14_gram57_left.bind (run row30493Orientation.signs 16 0x5061743043104392876261527632703242314031765031208653215363525032) = box30493_14_gram58_run0 :=
  box30493_14_gram58_run0_eq

private def box30493_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram58_run0 0 0 2 3 (92032414886819) false).map Grid.toRows)
private def box30493_14_gram58_left : Option (Grid 12) := box30493_14_gram58_leftRows.map Grid.ofRows
private theorem box30493_14_gram58_left_eq : splitChild? row30493Orientation.signs box30493_14_gram58_run0 0 0 2 3 (92032414886819) false = box30493_14_gram58_left := by decide +kernel

private def box30493_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram58_run0 0 0 2 3 (92032414886819) true).map Grid.toRows)
private def box30493_14_gram58_right : Option (Grid 12) := box30493_14_gram58_rightRows.map Grid.ofRows
private theorem box30493_14_gram58_right_eq : splitChild? row30493Orientation.signs box30493_14_gram58_run0 0 0 2 3 (92032414886819) true = box30493_14_gram58_right := by decide +kernel

private def box30493_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram58_left.bind (run row30493Orientation.signs 11 0x81735471a34174317120439270325032635142313120))).map Grid.toRows)
private def box30493_14_gram59_run0 : Option (Grid 12) := box30493_14_gram59_run0Rows.map Grid.ofRows
private theorem box30493_14_gram59_run0_eq : (box30493_14_gram58_left.bind (run row30493Orientation.signs 11 0x81735471a34174317120439270325032635142313120)) = box30493_14_gram59_run0 := by decide +kernel

private theorem box30493_14_gram59_run : box30493_14_gram58_left.bind (run row30493Orientation.signs 11 0x81735471a34174317120439270325032635142313120) = box30493_14_gram59_run0 :=
  box30493_14_gram59_run0_eq

private def box30493_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram59_run0 0 0 3 5 (-113411671391740) false).map Grid.toRows)
private def box30493_14_gram59_left : Option (Grid 12) := box30493_14_gram59_leftRows.map Grid.ofRows
private theorem box30493_14_gram59_left_eq : splitChild? row30493Orientation.signs box30493_14_gram59_run0 0 0 3 5 (-113411671391740) false = box30493_14_gram59_left := by decide +kernel

private def box30493_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram59_run0 0 0 3 5 (-113411671391740) true).map Grid.toRows)
private def box30493_14_gram59_right : Option (Grid 12) := box30493_14_gram59_rightRows.map Grid.ofRows
private theorem box30493_14_gram59_right_eq : splitChild? row30493Orientation.signs box30493_14_gram59_run0 0 0 3 5 (-113411671391740) true = box30493_14_gram59_right := by decide +kernel

private def box30493_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram59_left.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_14_gram60_run0 : Option (Grid 12) := box30493_14_gram60_run0Rows.map Grid.ofRows
private theorem box30493_14_gram60_run0_eq : (box30493_14_gram59_left.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_14_gram60_run0 := by decide +kernel

private theorem box30493_14_gram60_run : box30493_14_gram59_left.bind (run row30493Orientation.signs 2 0x65326351) = box30493_14_gram60_run0 :=
  box30493_14_gram60_run0_eq

def box30493_14_gram60 : Tree 12 := .close 2 0x65326351
private theorem box30493_14_gram60_checked : box30493_14_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram60_run (by decide +kernel)

private def box30493_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram59_right.bind (run row30493Orientation.signs 32 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560a160a086a6b0a086b075a6b0a680b560b075a041b5604085b075a1845480b56084bab475b075b860b5607450b075807387536072756276328653745381536352))).map Grid.toRows)
private def box30493_14_gram61_run0 : Option (Grid 12) := box30493_14_gram61_run0Rows.map Grid.ofRows
private theorem box30493_14_gram61_run0_eq : (box30493_14_gram59_right.bind (run row30493Orientation.signs 32 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560a160a086a6b0a086b075a6b0a680b560b075a041b5604085b075a1845480b56084bab475b075b860b5607450b075807387536072756276328653745381536352)) = box30493_14_gram61_run0 := by decide +kernel

private def box30493_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram61_run0.bind (run row30493Orientation.signs 17 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560))).map Grid.toRows)
private def box30493_14_gram61_run32 : Option (Grid 12) := box30493_14_gram61_run32Rows.map Grid.ofRows
private theorem box30493_14_gram61_run32_eq : (box30493_14_gram61_run0.bind (run row30493Orientation.signs 17 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560)) = box30493_14_gram61_run32 := by decide +kernel

private theorem box30493_14_gram61_run : box30493_14_gram59_right.bind (run row30493Orientation.signs 49 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560a160a086a6b0a086b075a6b0a680b560b075a041b5604085b075a1845480b56084bab475b075b860b5607450b075807387536072756276328653745381536352) = box30493_14_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560a160a086a6b0a086b075a6b0a680b560b075a041b5604085b075a1845480b56084bab475b075b860b5607450b075807387536072756276328653745381536352 box30493_14_gram61_run0_eq (box30493_14_gram61_run32_eq)

private def box30493_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram61_run32 0 0 2 3 (87863985224111) false).map Grid.toRows)
private def box30493_14_gram61_left : Option (Grid 12) := box30493_14_gram61_leftRows.map Grid.ofRows
private theorem box30493_14_gram61_left_eq : splitChild? row30493Orientation.signs box30493_14_gram61_run32 0 0 2 3 (87863985224111) false = box30493_14_gram61_left := by decide +kernel

private def box30493_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram61_run32 0 0 2 3 (87863985224111) true).map Grid.toRows)
private def box30493_14_gram61_right : Option (Grid 12) := box30493_14_gram61_rightRows.map Grid.ofRows
private theorem box30493_14_gram61_right_eq : splitChild? row30493Orientation.signs box30493_14_gram61_run32 0 0 2 3 (87863985224111) true = box30493_14_gram61_right := by decide +kernel

private def box30493_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram61_left.bind (run row30493Orientation.signs 32 0x81bab860b160a1608650b1a8b0a8b07581738073a1638753607275627632a061a6b0b860b56086507120a386a086b07580738753865381536072756263527632703250326351a041a6b0b8a0a1603120))).map Grid.toRows)
private def box30493_14_gram62_run0 : Option (Grid 12) := box30493_14_gram62_run0Rows.map Grid.ofRows
private theorem box30493_14_gram62_run0_eq : (box30493_14_gram61_left.bind (run row30493Orientation.signs 32 0x81bab860b160a1608650b1a8b0a8b07581738073a1638753607275627632a061a6b0b860b56086507120a386a086b07580738753865381536072756263527632703250326351a041a6b0b8a0a1603120)) = box30493_14_gram62_run0 := by decide +kernel

private def box30493_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram62_run0.bind (run row30493Orientation.signs 8 0x81bab860b160a1608650b1a8b0a8b075))).map Grid.toRows)
private def box30493_14_gram62_run32 : Option (Grid 12) := box30493_14_gram62_run32Rows.map Grid.ofRows
private theorem box30493_14_gram62_run32_eq : (box30493_14_gram62_run0.bind (run row30493Orientation.signs 8 0x81bab860b160a1608650b1a8b0a8b075)) = box30493_14_gram62_run32 := by decide +kernel

private theorem box30493_14_gram62_run : box30493_14_gram61_left.bind (run row30493Orientation.signs 40 0x81bab860b160a1608650b1a8b0a8b07581738073a1638753607275627632a061a6b0b860b56086507120a386a086b07580738753865381536072756263527632703250326351a041a6b0b8a0a1603120) = box30493_14_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81bab860b160a1608650b1a8b0a8b07581738073a1638753607275627632a061a6b0b860b56086507120a386a086b07580738753865381536072756263527632703250326351a041a6b0b8a0a1603120 box30493_14_gram62_run0_eq (box30493_14_gram62_run32_eq)

def box30493_14_gram62 : Tree 12 := .close 40 0x81bab860b160a1608650b1a8b0a8b07581738073a1638753607275627632a061a6b0b860b56086507120a386a086b07580738753865381536072756263527632703250326351a041a6b0b8a0a1603120
private theorem box30493_14_gram62_checked : box30493_14_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram62_run (by decide +kernel)

private def box30493_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram61_right.bind (run row30493Orientation.signs 28 0xa065a683a583a56360727632a361a0615021a6b03120a386a086b075807387538653615321536072756263527632753270325032a041a160))).map Grid.toRows)
private def box30493_14_gram63_run0 : Option (Grid 12) := box30493_14_gram63_run0Rows.map Grid.ofRows
private theorem box30493_14_gram63_run0_eq : (box30493_14_gram61_right.bind (run row30493Orientation.signs 28 0xa065a683a583a56360727632a361a0615021a6b03120a386a086b075807387538653615321536072756263527632753270325032a041a160)) = box30493_14_gram63_run0 := by decide +kernel

private theorem box30493_14_gram63_run : box30493_14_gram61_right.bind (run row30493Orientation.signs 28 0xa065a683a583a56360727632a361a0615021a6b03120a386a086b075807387538653615321536072756263527632753270325032a041a160) = box30493_14_gram63_run0 :=
  box30493_14_gram63_run0_eq

def box30493_14_gram63 : Tree 12 := .close 28 0xa065a683a583a56360727632a361a0615021a6b03120a386a086b075807387538653615321536072756263527632753270325032a041a160
private theorem box30493_14_gram63_checked : box30493_14_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram63_run (by decide +kernel)

def box30493_14_gram61 : Tree 12 := .split 49 0xa086a041a6b0a160a086a041a6b0a160a086a041a6b0a160a086b075a041a6b0b560a160a086a6b0a086b075a6b0a680b560b075a041b5604085b075a1845480b56084bab475b075b860b5607450b075807387536072756276328653745381536352 2 3 (87863985224111) box30493_14_gram62 box30493_14_gram63
private theorem box30493_14_gram61_checked : box30493_14_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram61_run box30493_14_gram61_left_eq box30493_14_gram61_right_eq box30493_14_gram62_checked box30493_14_gram63_checked

def box30493_14_gram59 : Tree 12 := .split 11 0x81735471a34174317120439270325032635142313120 3 5 (-113411671391740) box30493_14_gram60 box30493_14_gram61
private theorem box30493_14_gram59_checked : box30493_14_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram59_run box30493_14_gram59_left_eq box30493_14_gram59_right_eq box30493_14_gram60_checked box30493_14_gram61_checked

private def box30493_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram58_right.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_14_gram64_run0 : Option (Grid 12) := box30493_14_gram64_run0Rows.map Grid.ofRows
private theorem box30493_14_gram64_run0_eq : (box30493_14_gram58_right.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_14_gram64_run0 := by decide +kernel

private theorem box30493_14_gram64_run : box30493_14_gram58_right.bind (run row30493Orientation.signs 2 0x65326351) = box30493_14_gram64_run0 :=
  box30493_14_gram64_run0_eq

def box30493_14_gram64 : Tree 12 := .close 2 0x65326351
private theorem box30493_14_gram64_checked : box30493_14_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram64_run (by decide +kernel)

def box30493_14_gram58 : Tree 12 := .split 16 0x5061743043104392876261527632703242314031765031208653215363525032 2 3 (92032414886819) box30493_14_gram59 box30493_14_gram64
theorem box30493_14_gram58_checked : box30493_14_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram58_run box30493_14_gram58_left_eq box30493_14_gram58_right_eq box30493_14_gram59_checked box30493_14_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
