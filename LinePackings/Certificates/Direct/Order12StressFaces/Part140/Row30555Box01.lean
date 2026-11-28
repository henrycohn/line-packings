module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box30555_1_start : Option (Grid 12) := box30555_1_startRows.map Grid.ofRows
private theorem box30555_1_start_eq : (some (angleStart row30555Pattern row30555Cuts (205265626766245, 206743370393976))) = box30555_1_start := by decide +kernel

private def box30555_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_start.bind (run row30555Orientation.signs 13 0x719470b2b07242b794a7a59770b67193806387b2b0828762b062))).map Grid.toRows)
private def box30555_1_gram0_run0 : Option (Grid 12) := box30555_1_gram0_run0Rows.map Grid.ofRows
private theorem box30555_1_gram0_run0_eq : (box30555_1_start.bind (run row30555Orientation.signs 13 0x719470b2b07242b794a7a59770b67193806387b2b0828762b062)) = box30555_1_gram0_run0 := by decide +kernel

private theorem box30555_1_gram0_run : box30555_1_start.bind (run row30555Orientation.signs 13 0x719470b2b07242b794a7a59770b67193806387b2b0828762b062) = box30555_1_gram0_run0 :=
  box30555_1_gram0_run0_eq

private def box30555_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_1_gram0_run0 0 0 5 11 (104936877492993) false).map Grid.toRows)
private def box30555_1_gram0_left : Option (Grid 12) := box30555_1_gram0_leftRows.map Grid.ofRows
private theorem box30555_1_gram0_left_eq : splitChild? row30555Orientation.signs box30555_1_gram0_run0 0 0 5 11 (104936877492993) false = box30555_1_gram0_left := by decide +kernel

private def box30555_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_1_gram0_run0 0 0 5 11 (104936877492993) true).map Grid.toRows)
private def box30555_1_gram0_right : Option (Grid 12) := box30555_1_gram0_rightRows.map Grid.ofRows
private theorem box30555_1_gram0_right_eq : splitChild? row30555Orientation.signs box30555_1_gram0_run0 0 0 5 11 (104936877492993) true = box30555_1_gram0_right := by decide +kernel

private theorem box30555_1_gram1_run : box30555_1_gram0_left.bind (run row30555Orientation.signs 0 0x0) = box30555_1_gram0_left :=
  run_from_zero row30555Orientation.signs 0 box30555_1_gram0_left

private def box30555_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_1_gram0_left 0 0 5 11 (61420908710451) false).map Grid.toRows)
private def box30555_1_gram1_left : Option (Grid 12) := box30555_1_gram1_leftRows.map Grid.ofRows
private theorem box30555_1_gram1_left_eq : splitChild? row30555Orientation.signs box30555_1_gram0_left 0 0 5 11 (61420908710451) false = box30555_1_gram1_left := by decide +kernel

private def box30555_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_1_gram0_left 0 0 5 11 (61420908710451) true).map Grid.toRows)
private def box30555_1_gram1_right : Option (Grid 12) := box30555_1_gram1_rightRows.map Grid.ofRows
private theorem box30555_1_gram1_right_eq : splitChild? row30555Orientation.signs box30555_1_gram0_left 0 0 5 11 (61420908710451) true = box30555_1_gram1_right := by decide +kernel

private def box30555_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram1_left.bind (run row30555Orientation.signs 32 0x321032a931a921a992b791a7a297a2b692b5b9759175a265a1b475b27562b152a371b941b5413160712071a5ba756175a1b4b15465b2b1526152215065b754a7a597b985ba7575b250b2))).map Grid.toRows)
private def box30555_1_gram2_run0 : Option (Grid 12) := box30555_1_gram2_run0Rows.map Grid.ofRows
private theorem box30555_1_gram2_run0_eq : (box30555_1_gram1_left.bind (run row30555Orientation.signs 32 0x321032a931a921a992b791a7a297a2b692b5b9759175a265a1b475b27562b152a371b941b5413160712071a5ba756175a1b4b15465b2b1526152215065b754a7a597b985ba7575b250b2)) = box30555_1_gram2_run0 := by decide +kernel

private def box30555_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram2_run0.bind (run row30555Orientation.signs 5 0x321032a931a921a992b7))).map Grid.toRows)
private def box30555_1_gram2_run32 : Option (Grid 12) := box30555_1_gram2_run32Rows.map Grid.ofRows
private theorem box30555_1_gram2_run32_eq : (box30555_1_gram2_run0.bind (run row30555Orientation.signs 5 0x321032a931a921a992b7)) = box30555_1_gram2_run32 := by decide +kernel

private theorem box30555_1_gram2_run : box30555_1_gram1_left.bind (run row30555Orientation.signs 37 0x321032a931a921a992b791a7a297a2b692b5b9759175a265a1b475b27562b152a371b941b5413160712071a5ba756175a1b4b15465b2b1526152215065b754a7a597b985ba7575b250b2) = box30555_1_gram2_run32 :=
  run_from_eq row30555Orientation.signs 32 5 0x321032a931a921a992b791a7a297a2b692b5b9759175a265a1b475b27562b152a371b941b5413160712071a5ba756175a1b4b15465b2b1526152215065b754a7a597b985ba7575b250b2 box30555_1_gram2_run0_eq (box30555_1_gram2_run32_eq)

def box30555_1_gram2 : Tree 12 := .close 37 0x321032a931a921a992b791a7a297a2b692b5b9759175a265a1b475b27562b152a371b941b5413160712071a5ba756175a1b4b15465b2b1526152215065b754a7a597b985ba7575b250b2
private theorem box30555_1_gram2_checked : box30555_1_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_1_gram2_run (by decide +kernel)

private def box30555_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram1_right.bind (run row30555Orientation.signs 32 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a574927497838163b942547142513160712092b754a7a597b985b975a175917561752175987484b2756261524251b15465b25471712065b754a7a5975497217575b250b2))).map Grid.toRows)
private def box30555_1_gram3_run0 : Option (Grid 12) := box30555_1_gram3_run0Rows.map Grid.ofRows
private theorem box30555_1_gram3_run0_eq : (box30555_1_gram1_right.bind (run row30555Orientation.signs 32 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a574927497838163b942547142513160712092b754a7a597b985b975a175917561752175987484b2756261524251b15465b25471712065b754a7a5975497217575b250b2)) = box30555_1_gram3_run0 := by decide +kernel

private def box30555_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram3_run0.bind (run row30555Orientation.signs 32 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a5749274))).map Grid.toRows)
private def box30555_1_gram3_run32 : Option (Grid 12) := box30555_1_gram3_run32Rows.map Grid.ofRows
private theorem box30555_1_gram3_run32_eq : (box30555_1_gram3_run0.bind (run row30555Orientation.signs 32 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a5749274)) = box30555_1_gram3_run32 := by decide +kernel

private def box30555_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram3_run32.bind (run row30555Orientation.signs 22 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a7))).map Grid.toRows)
private def box30555_1_gram3_run64 : Option (Grid 12) := box30555_1_gram3_run64Rows.map Grid.ofRows
private theorem box30555_1_gram3_run64_eq : (box30555_1_gram3_run32.bind (run row30555Orientation.signs 22 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a7)) = box30555_1_gram3_run64 := by decide +kernel

private theorem box30555_1_gram3_run : box30555_1_gram1_right.bind (run row30555Orientation.signs 86 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a574927497838163b942547142513160712092b754a7a597b985b975a175917561752175987484b2756261524251b15465b25471712065b754a7a5975497217575b250b2) = box30555_1_gram3_run64 :=
  run_from_eq row30555Orientation.signs 32 54 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a574927497838163b942547142513160712092b754a7a597b985b975a175917561752175987484b2756261524251b15465b25471712065b754a7a5975497217575b250b2 box30555_1_gram3_run0_eq (run_from_eq row30555Orientation.signs 32 22 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a5749274 box30555_1_gram3_run32_eq (box30555_1_gram3_run64_eq))

def box30555_1_gram3 : Tree 12 := .close 86 0x805484738073874384b270b250b140b14391547142514051b541b0413160b120712061a950b896b794a754a74386917521b4b1947194a174b05484b270b240b24072b94250b143915471845174514251b0514051b120712021b994a754a7a59742b59175b1947194a574927497838163b942547142513160712092b754a7a597b985b975a175917561752175987484b2756261524251b15465b25471712065b754a7a5975497217575b250b2
private theorem box30555_1_gram3_checked : box30555_1_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30555_1_gram3_run (by decide +kernel)

def box30555_1_gram1 : Tree 12 := .split 0 0x0 5 11 (61420908710451) box30555_1_gram2 box30555_1_gram3
private theorem box30555_1_gram1_checked : box30555_1_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_1_gram1_run box30555_1_gram1_left_eq box30555_1_gram1_right_eq box30555_1_gram2_checked box30555_1_gram3_checked

private def box30555_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram0_right.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051504140b992b7b597b197b985b19490b292b7b597b985712050b8b5974097b9852175719490b292b794a754a7b597a597b9859783985353b8b576b975b37565b2))).map Grid.toRows)
private def box30555_1_gram4_run0 : Option (Grid 12) := box30555_1_gram4_run0Rows.map Grid.ofRows
private theorem box30555_1_gram4_run0_eq : (box30555_1_gram0_right.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051504140b992b7b597b197b985b19490b292b7b597b985712050b8b5974097b9852175719490b292b794a754a7b597a597b9859783985353b8b576b975b37565b2)) = box30555_1_gram4_run0 := by decide +kernel

private def box30555_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram4_run0.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051))).map Grid.toRows)
private def box30555_1_gram4_run32 : Option (Grid 12) := box30555_1_gram4_run32Rows.map Grid.ofRows
private theorem box30555_1_gram4_run32_eq : (box30555_1_gram4_run0.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051)) = box30555_1_gram4_run32 := by decide +kernel

private def box30555_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram4_run32.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b2))).map Grid.toRows)
private def box30555_1_gram4_run64 : Option (Grid 12) := box30555_1_gram4_run64Rows.map Grid.ofRows
private theorem box30555_1_gram4_run64_eq : (box30555_1_gram4_run32.bind (run row30555Orientation.signs 32 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b2)) = box30555_1_gram4_run64 := by decide +kernel

private def box30555_1_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_1_gram4_run64.bind (run row30555Orientation.signs 2 0x40b14051))).map Grid.toRows)
private def box30555_1_gram4_run96 : Option (Grid 12) := box30555_1_gram4_run96Rows.map Grid.ofRows
private theorem box30555_1_gram4_run96_eq : (box30555_1_gram4_run64.bind (run row30555Orientation.signs 2 0x40b14051)) = box30555_1_gram4_run96 := by decide +kernel

private theorem box30555_1_gram4_run : box30555_1_gram0_right.bind (run row30555Orientation.signs 98 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051504140b992b7b597b197b985b19490b292b7b597b985712050b8b5974097b9852175719490b292b794a754a7b597a597b9859783985353b8b576b975b37565b2) = box30555_1_gram4_run96 :=
  run_from_eq row30555Orientation.signs 32 66 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051504140b992b7b597b197b985b19490b292b7b597b985712050b8b5974097b9852175719490b292b794a754a7b597a597b9859783985353b8b576b975b37565b2 box30555_1_gram4_run0_eq (run_from_eq row30555Orientation.signs 32 34 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051 box30555_1_gram4_run32_eq (run_from_eq row30555Orientation.signs 32 2 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b2 box30555_1_gram4_run64_eq (box30555_1_gram4_run96_eq)))

def box30555_1_gram4 : Tree 12 := .close 98 0x40b14051b140b12021b950b892b754a740b6b9856475b194b094a574806390b260b25471b0514051504186b0b940b520b1207120541021b940b950b8b985b194b09490b270b2b0514051504192b0b12040b950b892b7b597b985b194b09490b2b0514051504140b950b892b7b597b985b051504140b950b8b597b197b985b19490b2b051504140b992b7b597b197b985b19490b292b7b597b985712050b8b5974097b9852175719490b292b794a754a7b597a597b9859783985353b8b576b975b37565b2
private theorem box30555_1_gram4_checked : box30555_1_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30555_1_gram4_run (by decide +kernel)

def box30555_1_gram0 : Tree 12 := .split 13 0x719470b2b07242b794a7a59770b67193806387b2b0828762b062 5 11 (104936877492993) box30555_1_gram1 box30555_1_gram4
private theorem box30555_1_gram0_checked : box30555_1_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_1_start = true :=
  Tree.checkToFrom_split_eq box30555_1_gram0_run box30555_1_gram0_left_eq box30555_1_gram0_right_eq box30555_1_gram1_checked box30555_1_gram4_checked

def box30555_1 : CoherenceTree 12 := .box box30555_1_gram0

theorem box30555_1_checked : box30555_1.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box30555_1_gram0)
    box30555_1_start_eq box30555_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
