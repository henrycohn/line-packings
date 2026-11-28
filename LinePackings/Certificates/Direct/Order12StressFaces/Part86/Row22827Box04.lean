module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22827_4_start : Option (Grid 12) := box22827_4_startRows.map Grid.ofRows
private theorem box22827_4_start_eq : (some (angleStart row22827Pattern row22827Cuts (206004498580110, 206373934487043))) = box22827_4_start := by decide +kernel

private def box22827_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_start.bind (run row22827Orientation.signs 17 0x21303210b37521537382a08221303210b3a9b175a6742153a3827351853164903280))).map Grid.toRows)
private def box22827_4_gram0_run0 : Option (Grid 12) := box22827_4_gram0_run0Rows.map Grid.ofRows
private theorem box22827_4_gram0_run0_eq : (box22827_4_start.bind (run row22827Orientation.signs 17 0x21303210b37521537382a08221303210b3a9b175a6742153a3827351853164903280)) = box22827_4_gram0_run0 := by decide +kernel

private theorem box22827_4_gram0_run : box22827_4_start.bind (run row22827Orientation.signs 17 0x21303210b37521537382a08221303210b3a9b175a6742153a3827351853164903280) = box22827_4_gram0_run0 :=
  box22827_4_gram0_run0_eq

private def box22827_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram0_run0 0 0 6 10 (96171238621019) false).map Grid.toRows)
private def box22827_4_gram0_left : Option (Grid 12) := box22827_4_gram0_leftRows.map Grid.ofRows
private theorem box22827_4_gram0_left_eq : splitChild? row22827Orientation.signs box22827_4_gram0_run0 0 0 6 10 (96171238621019) false = box22827_4_gram0_left := by decide +kernel

private def box22827_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram0_run0 0 0 6 10 (96171238621019) true).map Grid.toRows)
private def box22827_4_gram0_right : Option (Grid 12) := box22827_4_gram0_rightRows.map Grid.ofRows
private theorem box22827_4_gram0_right_eq : splitChild? row22827Orientation.signs box22827_4_gram0_run0 0 0 6 10 (96171238621019) true = box22827_4_gram0_right := by decide +kernel

private def box22827_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram0_left.bind (run row22827Orientation.signs 13 0x8032502132102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22827_4_gram1_run0 : Option (Grid 12) := box22827_4_gram1_run0Rows.map Grid.ofRows
private theorem box22827_4_gram1_run0_eq : (box22827_4_gram0_left.bind (run row22827Orientation.signs 13 0x8032502132102153213032102153213032102153213032102153)) = box22827_4_gram1_run0 := by decide +kernel

private theorem box22827_4_gram1_run : box22827_4_gram0_left.bind (run row22827Orientation.signs 13 0x8032502132102153213032102153213032102153213032102153) = box22827_4_gram1_run0 :=
  box22827_4_gram1_run0_eq

private def box22827_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram1_run0 0 0 6 10 (58117673353498) false).map Grid.toRows)
private def box22827_4_gram1_left : Option (Grid 12) := box22827_4_gram1_leftRows.map Grid.ofRows
private theorem box22827_4_gram1_left_eq : splitChild? row22827Orientation.signs box22827_4_gram1_run0 0 0 6 10 (58117673353498) false = box22827_4_gram1_left := by decide +kernel

private def box22827_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram1_run0 0 0 6 10 (58117673353498) true).map Grid.toRows)
private def box22827_4_gram1_right : Option (Grid 12) := box22827_4_gram1_rightRows.map Grid.ofRows
private theorem box22827_4_gram1_right_eq : splitChild? row22827Orientation.signs box22827_4_gram1_run0 0 0 6 10 (58117673353498) true = box22827_4_gram1_right := by decide +kernel

private def box22827_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_4_gram2_run0 : Option (Grid 12) := box22827_4_gram2_run0Rows.map Grid.ofRows
private theorem box22827_4_gram2_run0_eq : (box22827_4_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_4_gram2_run0 := by decide +kernel

private theorem box22827_4_gram2_run : box22827_4_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_4_gram2_run0 :=
  box22827_4_gram2_run0_eq

def box22827_4_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_4_gram2_checked : box22827_4_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_4_gram2_run (by decide +kernel)

private def box22827_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram1_right.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_4_gram3_run0 : Option (Grid 12) := box22827_4_gram3_run0Rows.map Grid.ofRows
private theorem box22827_4_gram3_run0_eq : (box22827_4_gram1_right.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_4_gram3_run0 := by decide +kernel

private theorem box22827_4_gram3_run : box22827_4_gram1_right.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_4_gram3_run0 :=
  box22827_4_gram3_run0_eq

private def box22827_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram3_run0 0 0 4 6 (-47021498930370) false).map Grid.toRows)
private def box22827_4_gram3_left : Option (Grid 12) := box22827_4_gram3_leftRows.map Grid.ofRows
private theorem box22827_4_gram3_left_eq : splitChild? row22827Orientation.signs box22827_4_gram3_run0 0 0 4 6 (-47021498930370) false = box22827_4_gram3_left := by decide +kernel

private def box22827_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram3_run0 0 0 4 6 (-47021498930370) true).map Grid.toRows)
private def box22827_4_gram3_right : Option (Grid 12) := box22827_4_gram3_rightRows.map Grid.ofRows
private theorem box22827_4_gram3_right_eq : splitChild? row22827Orientation.signs box22827_4_gram3_run0 0 0 4 6 (-47021498930370) true = box22827_4_gram3_right := by decide +kernel

private def box22827_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram3_left.bind (run row22827Orientation.signs 25 0x6582853287b1851085b680b665718761b051b18676a461946490b0a991b79764a0649064649065b7b096409676a461849064))).map Grid.toRows)
private def box22827_4_gram4_run0 : Option (Grid 12) := box22827_4_gram4_run0Rows.map Grid.ofRows
private theorem box22827_4_gram4_run0_eq : (box22827_4_gram3_left.bind (run row22827Orientation.signs 25 0x6582853287b1851085b680b665718761b051b18676a461946490b0a991b79764a0649064649065b7b096409676a461849064)) = box22827_4_gram4_run0 := by decide +kernel

private theorem box22827_4_gram4_run : box22827_4_gram3_left.bind (run row22827Orientation.signs 25 0x6582853287b1851085b680b665718761b051b18676a461946490b0a991b79764a0649064649065b7b096409676a461849064) = box22827_4_gram4_run0 :=
  box22827_4_gram4_run0_eq

private def box22827_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram4_run0 0 0 6 10 (77144455987258) false).map Grid.toRows)
private def box22827_4_gram4_left : Option (Grid 12) := box22827_4_gram4_leftRows.map Grid.ofRows
private theorem box22827_4_gram4_left_eq : splitChild? row22827Orientation.signs box22827_4_gram4_run0 0 0 6 10 (77144455987258) false = box22827_4_gram4_left := by decide +kernel

private def box22827_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_4_gram4_run0 0 0 6 10 (77144455987258) true).map Grid.toRows)
private def box22827_4_gram4_right : Option (Grid 12) := box22827_4_gram4_rightRows.map Grid.ofRows
private theorem box22827_4_gram4_right_eq : splitChild? row22827Orientation.signs box22827_4_gram4_run0 0 0 6 10 (77144455987258) true = box22827_4_gram4_right := by decide +kernel

private def box22827_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram4_left.bind (run row22827Orientation.signs 9 0x42a7a28642868253538285b7b8a687a676a4))).map Grid.toRows)
private def box22827_4_gram5_run0 : Option (Grid 12) := box22827_4_gram5_run0Rows.map Grid.ofRows
private theorem box22827_4_gram5_run0_eq : (box22827_4_gram4_left.bind (run row22827Orientation.signs 9 0x42a7a28642868253538285b7b8a687a676a4)) = box22827_4_gram5_run0 := by decide +kernel

private theorem box22827_4_gram5_run : box22827_4_gram4_left.bind (run row22827Orientation.signs 9 0x42a7a28642868253538285b7b8a687a676a4) = box22827_4_gram5_run0 :=
  box22827_4_gram5_run0_eq

def box22827_4_gram5 : Tree 12 := .close 9 0x42a7a28642868253538285b7b8a687a676a4
private theorem box22827_4_gram5_checked : box22827_4_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box22827_4_gram5_run (by decide +kernel)

private def box22827_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram4_right.bind (run row22827Orientation.signs 8 0x82a7a28687b58253538285b785b6b8a6))).map Grid.toRows)
private def box22827_4_gram6_run0 : Option (Grid 12) := box22827_4_gram6_run0Rows.map Grid.ofRows
private theorem box22827_4_gram6_run0_eq : (box22827_4_gram4_right.bind (run row22827Orientation.signs 8 0x82a7a28687b58253538285b785b6b8a6)) = box22827_4_gram6_run0 := by decide +kernel

private theorem box22827_4_gram6_run : box22827_4_gram4_right.bind (run row22827Orientation.signs 8 0x82a7a28687b58253538285b785b6b8a6) = box22827_4_gram6_run0 :=
  box22827_4_gram6_run0_eq

def box22827_4_gram6 : Tree 12 := .close 8 0x82a7a28687b58253538285b785b6b8a6
private theorem box22827_4_gram6_checked : box22827_4_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box22827_4_gram6_run (by decide +kernel)

def box22827_4_gram4 : Tree 12 := .split 25 0x6582853287b1851085b680b665718761b051b18676a461946490b0a991b79764a0649064649065b7b096409676a461849064 6 10 (77144455987258) box22827_4_gram5 box22827_4_gram6
private theorem box22827_4_gram4_checked : box22827_4_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_4_gram4_run box22827_4_gram4_left_eq box22827_4_gram4_right_eq box22827_4_gram5_checked box22827_4_gram6_checked

private def box22827_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram3_right.bind (run row22827Orientation.signs 13 0x8152813221303285825385b785b6876465828532851076a48064))).map Grid.toRows)
private def box22827_4_gram7_run0 : Option (Grid 12) := box22827_4_gram7_run0Rows.map Grid.ofRows
private theorem box22827_4_gram7_run0_eq : (box22827_4_gram3_right.bind (run row22827Orientation.signs 13 0x8152813221303285825385b785b6876465828532851076a48064)) = box22827_4_gram7_run0 := by decide +kernel

private theorem box22827_4_gram7_run : box22827_4_gram3_right.bind (run row22827Orientation.signs 13 0x8152813221303285825385b785b6876465828532851076a48064) = box22827_4_gram7_run0 :=
  box22827_4_gram7_run0_eq

def box22827_4_gram7 : Tree 12 := .close 13 0x8152813221303285825385b785b6876465828532851076a48064
private theorem box22827_4_gram7_checked : box22827_4_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box22827_4_gram7_run (by decide +kernel)

def box22827_4_gram3 : Tree 12 := .split 1 0xb8a6 4 6 (-47021498930370) box22827_4_gram4 box22827_4_gram7
private theorem box22827_4_gram3_checked : box22827_4_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_4_gram3_run box22827_4_gram3_left_eq box22827_4_gram3_right_eq box22827_4_gram4_checked box22827_4_gram7_checked

def box22827_4_gram1 : Tree 12 := .split 13 0x8032502132102153213032102153213032102153213032102153 6 10 (58117673353498) box22827_4_gram2 box22827_4_gram3
private theorem box22827_4_gram1_checked : box22827_4_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_4_gram1_run box22827_4_gram1_left_eq box22827_4_gram1_right_eq box22827_4_gram2_checked box22827_4_gram3_checked

private def box22827_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram0_right.bind (run row22827Orientation.signs 32 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b965a891b7a5b685b6b37565828532b8718571321073b997b3215387322130321073b5215321303210b3862153b87187212130321063a963a876a4215321303210))).map Grid.toRows)
private def box22827_4_gram8_run0 : Option (Grid 12) := box22827_4_gram8_run0Rows.map Grid.ofRows
private theorem box22827_4_gram8_run0_eq : (box22827_4_gram0_right.bind (run row22827Orientation.signs 32 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b965a891b7a5b685b6b37565828532b8718571321073b997b3215387322130321073b5215321303210b3862153b87187212130321063a963a876a4215321303210)) = box22827_4_gram8_run0 := by decide +kernel

private def box22827_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_4_gram8_run0.bind (run row22827Orientation.signs 17 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b9))).map Grid.toRows)
private def box22827_4_gram8_run32 : Option (Grid 12) := box22827_4_gram8_run32Rows.map Grid.ofRows
private theorem box22827_4_gram8_run32_eq : (box22827_4_gram8_run0.bind (run row22827Orientation.signs 17 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b9)) = box22827_4_gram8_run32 := by decide +kernel

private theorem box22827_4_gram8_run : box22827_4_gram0_right.bind (run row22827Orientation.signs 49 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b965a891b7a5b685b6b37565828532b8718571321073b997b3215387322130321073b5215321303210b3862153b87187212130321063a963a876a4215321303210) = box22827_4_gram8_run32 :=
  run_from_eq row22827Orientation.signs 32 17 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b965a891b7a5b685b6b37565828532b8718571321073b997b3215387322130321073b5215321303210b3862153b87187212130321063a963a876a4215321303210 box22827_4_gram8_run0_eq (box22827_4_gram8_run32_eq)

def box22827_4_gram8 : Tree 12 := .close 49 0x6153536263526152653265712160613063a853b7a3b6b386b37561846193635273b965a891b7a5b685b6b37565828532b8718571321073b997b3215387322130321073b5215321303210b3862153b87187212130321063a963a876a4215321303210
private theorem box22827_4_gram8_checked : box22827_4_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_4_gram8_run (by decide +kernel)

def box22827_4_gram0 : Tree 12 := .split 17 0x21303210b37521537382a08221303210b3a9b175a6742153a3827351853164903280 6 10 (96171238621019) box22827_4_gram1 box22827_4_gram8
private theorem box22827_4_gram0_checked : box22827_4_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_4_start = true :=
  Tree.checkToFrom_split_eq box22827_4_gram0_run box22827_4_gram0_left_eq box22827_4_gram0_right_eq box22827_4_gram1_checked box22827_4_gram8_checked

def box22827_4 : CoherenceTree 12 := .box box22827_4_gram0

theorem box22827_4_checked : box22827_4.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22827_4_gram0)
    box22827_4_start_eq box22827_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
