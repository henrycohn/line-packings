module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box21945_9_start : Option (Grid 12) := box21945_9_startRows.map Grid.ofRows
private theorem box21945_9_start_eq : (some (angleStart row21945Pattern row21945Cuts (209329421742506, 209698857649439))) = box21945_9_start := by decide +kernel

private def box21945_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_start.bind (run row21945Orientation.signs 10 0x43812130321084a6a26470642153853121403210))).map Grid.toRows)
private def box21945_9_gram0_run0 : Option (Grid 12) := box21945_9_gram0_run0Rows.map Grid.ofRows
private theorem box21945_9_gram0_run0_eq : (box21945_9_start.bind (run row21945Orientation.signs 10 0x43812130321084a6a26470642153853121403210)) = box21945_9_gram0_run0 := by decide +kernel

private theorem box21945_9_gram0_run : box21945_9_start.bind (run row21945Orientation.signs 10 0x43812130321084a6a26470642153853121403210) = box21945_9_gram0_run0 :=
  box21945_9_gram0_run0_eq

private def box21945_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram0_run0 0 0 1 2 (88627071595493) false).map Grid.toRows)
private def box21945_9_gram0_left : Option (Grid 12) := box21945_9_gram0_leftRows.map Grid.ofRows
private theorem box21945_9_gram0_left_eq : splitChild? row21945Orientation.signs box21945_9_gram0_run0 0 0 1 2 (88627071595493) false = box21945_9_gram0_left := by decide +kernel

private def box21945_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram0_run0 0 0 1 2 (88627071595493) true).map Grid.toRows)
private def box21945_9_gram0_right : Option (Grid 12) := box21945_9_gram0_rightRows.map Grid.ofRows
private theorem box21945_9_gram0_right_eq : splitChild? row21945Orientation.signs box21945_9_gram0_run0 0 0 1 2 (88627071595493) true = box21945_9_gram0_right := by decide +kernel

private def box21945_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram0_left.bind (run row21945Orientation.signs 4 0x2153617254323251))).map Grid.toRows)
private def box21945_9_gram1_run0 : Option (Grid 12) := box21945_9_gram1_run0Rows.map Grid.ofRows
private theorem box21945_9_gram1_run0_eq : (box21945_9_gram0_left.bind (run row21945Orientation.signs 4 0x2153617254323251)) = box21945_9_gram1_run0 := by decide +kernel

private theorem box21945_9_gram1_run : box21945_9_gram0_left.bind (run row21945Orientation.signs 4 0x2153617254323251) = box21945_9_gram1_run0 :=
  box21945_9_gram1_run0_eq

private def box21945_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram1_run0 0 0 1 2 (73690192447157) false).map Grid.toRows)
private def box21945_9_gram1_left : Option (Grid 12) := box21945_9_gram1_leftRows.map Grid.ofRows
private theorem box21945_9_gram1_left_eq : splitChild? row21945Orientation.signs box21945_9_gram1_run0 0 0 1 2 (73690192447157) false = box21945_9_gram1_left := by decide +kernel

private def box21945_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram1_run0 0 0 1 2 (73690192447157) true).map Grid.toRows)
private def box21945_9_gram1_right : Option (Grid 12) := box21945_9_gram1_rightRows.map Grid.ofRows
private theorem box21945_9_gram1_right_eq : splitChild? row21945Orientation.signs box21945_9_gram1_run0 0 0 1 2 (73690192447157) true = box21945_9_gram1_right := by decide +kernel

private def box21945_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram1_left.bind (run row21945Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21945_9_gram2_run0 : Option (Grid 12) := box21945_9_gram2_run0Rows.map Grid.ofRows
private theorem box21945_9_gram2_run0_eq : (box21945_9_gram1_left.bind (run row21945Orientation.signs 2 0x10323251)) = box21945_9_gram2_run0 := by decide +kernel

private theorem box21945_9_gram2_run : box21945_9_gram1_left.bind (run row21945Orientation.signs 2 0x10323251) = box21945_9_gram2_run0 :=
  box21945_9_gram2_run0_eq

def box21945_9_gram2 : Tree 12 := .close 2 0x10323251
private theorem box21945_9_gram2_checked : box21945_9_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_9_gram2_run (by decide +kernel)

private def box21945_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram1_right.bind (run row21945Orientation.signs 24 0x98718671b4909760946091609043946090439460b06571649163b0436372607265427342614270424321502140213210))).map Grid.toRows)
private def box21945_9_gram3_run0 : Option (Grid 12) := box21945_9_gram3_run0Rows.map Grid.ofRows
private theorem box21945_9_gram3_run0_eq : (box21945_9_gram1_right.bind (run row21945Orientation.signs 24 0x98718671b4909760946091609043946090439460b06571649163b0436372607265427342614270424321502140213210)) = box21945_9_gram3_run0 := by decide +kernel

private theorem box21945_9_gram3_run : box21945_9_gram1_right.bind (run row21945Orientation.signs 24 0x98718671b4909760946091609043946090439460b06571649163b0436372607265427342614270424321502140213210) = box21945_9_gram3_run0 :=
  box21945_9_gram3_run0_eq

private def box21945_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram3_run0 0 0 1 2 (81158632021325) false).map Grid.toRows)
private def box21945_9_gram3_left : Option (Grid 12) := box21945_9_gram3_leftRows.map Grid.ofRows
private theorem box21945_9_gram3_left_eq : splitChild? row21945Orientation.signs box21945_9_gram3_run0 0 0 1 2 (81158632021325) false = box21945_9_gram3_left := by decide +kernel

private def box21945_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram3_run0 0 0 1 2 (81158632021325) true).map Grid.toRows)
private def box21945_9_gram3_right : Option (Grid 12) := box21945_9_gram3_rightRows.map Grid.ofRows
private theorem box21945_9_gram3_right_eq : splitChild? row21945Orientation.signs box21945_9_gram3_run0 0 0 1 2 (81158632021325) true = box21945_9_gram3_right := by decide +kernel

private def box21945_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram3_left.bind (run row21945Orientation.signs 32 0x95baa5b9a586a9b5a9749543853286718271654194606520a5b9a586a784a97471648493a74395439043607265427342614270428532843281328271542153214321502140213210))).map Grid.toRows)
private def box21945_9_gram4_run0 : Option (Grid 12) := box21945_9_gram4_run0Rows.map Grid.ofRows
private theorem box21945_9_gram4_run0_eq : (box21945_9_gram3_left.bind (run row21945Orientation.signs 32 0x95baa5b9a586a9b5a9749543853286718271654194606520a5b9a586a784a97471648493a74395439043607265427342614270428532843281328271542153214321502140213210)) = box21945_9_gram4_run0 := by decide +kernel

private def box21945_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram4_run0.bind (run row21945Orientation.signs 4 0x95baa5b9a586a9b5))).map Grid.toRows)
private def box21945_9_gram4_run32 : Option (Grid 12) := box21945_9_gram4_run32Rows.map Grid.ofRows
private theorem box21945_9_gram4_run32_eq : (box21945_9_gram4_run0.bind (run row21945Orientation.signs 4 0x95baa5b9a586a9b5)) = box21945_9_gram4_run32 := by decide +kernel

private theorem box21945_9_gram4_run : box21945_9_gram3_left.bind (run row21945Orientation.signs 36 0x95baa5b9a586a9b5a9749543853286718271654194606520a5b9a586a784a97471648493a74395439043607265427342614270428532843281328271542153214321502140213210) = box21945_9_gram4_run32 :=
  run_from_eq row21945Orientation.signs 32 4 0x95baa5b9a586a9b5a9749543853286718271654194606520a5b9a586a784a97471648493a74395439043607265427342614270428532843281328271542153214321502140213210 box21945_9_gram4_run0_eq (box21945_9_gram4_run32_eq)

def box21945_9_gram4 : Tree 12 := .close 36 0x95baa5b9a586a9b5a9749543853286718271654194606520a5b9a586a784a97471648493a74395439043607265427342614270428532843281328271542153214321502140213210
private theorem box21945_9_gram4_checked : box21945_9_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box21945_9_gram4_run (by decide +kernel)

private def box21945_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram3_right.bind (run row21945Orientation.signs 32 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a0549543904386716571b69097609460a5b9a586a974b054a7439543b043a0439043657260726542714261427042853275328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21945_9_gram5_run0 : Option (Grid 12) := box21945_9_gram5_run0Rows.map Grid.ofRows
private theorem box21945_9_gram5_run0_eq : (box21945_9_gram3_right.bind (run row21945Orientation.signs 32 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a0549543904386716571b69097609460a5b9a586a974b054a7439543b043a0439043657260726542714261427042853275328132803282715421732153214321502140213210)) = box21945_9_gram5_run0 := by decide +kernel

private def box21945_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram5_run0.bind (run row21945Orientation.signs 15 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a05495439043))).map Grid.toRows)
private def box21945_9_gram5_run32 : Option (Grid 12) := box21945_9_gram5_run32Rows.map Grid.ofRows
private theorem box21945_9_gram5_run32_eq : (box21945_9_gram5_run0.bind (run row21945Orientation.signs 15 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a05495439043)) = box21945_9_gram5_run32 := by decide +kernel

private theorem box21945_9_gram5_run : box21945_9_gram3_right.bind (run row21945Orientation.signs 47 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a0549543904386716571b69097609460a5b9a586a974b054a7439543b043a0439043657260726542714261427042853275328132803282715421732153214321502140213210) = box21945_9_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 15 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a0549543904386716571b69097609460a5b9a586a974b054a7439543b043a0439043657260726542714261427042853275328132803282715421732153214321502140213210 box21945_9_gram5_run0_eq (box21945_9_gram5_run32_eq)

def box21945_9_gram5 : Tree 12 := .close 47 0xb4a0b490946090baa0b9b0a9a086a9b5b065a974a674a754a0549543904386716571b69097609460a5b9a586a974b054a7439543b043a0439043657260726542714261427042853275328132803282715421732153214321502140213210
private theorem box21945_9_gram5_checked : box21945_9_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box21945_9_gram5_run (by decide +kernel)

def box21945_9_gram3 : Tree 12 := .split 24 0x98718671b4909760946091609043946090439460b06571649163b0436372607265427342614270424321502140213210 1 2 (81158632021325) box21945_9_gram4 box21945_9_gram5
private theorem box21945_9_gram3_checked : box21945_9_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21945_9_gram3_run box21945_9_gram3_left_eq box21945_9_gram3_right_eq box21945_9_gram4_checked box21945_9_gram5_checked

def box21945_9_gram1 : Tree 12 := .split 4 0x2153617254323251 1 2 (73690192447157) box21945_9_gram2 box21945_9_gram3
private theorem box21945_9_gram1_checked : box21945_9_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_9_gram1_run box21945_9_gram1_left_eq box21945_9_gram1_right_eq box21945_9_gram2_checked box21945_9_gram3_checked

private def box21945_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram0_right.bind (run row21945Orientation.signs 18 0x946021303210607270428132823140314321213032106172714254327132827121303210))).map Grid.toRows)
private def box21945_9_gram6_run0 : Option (Grid 12) := box21945_9_gram6_run0Rows.map Grid.ofRows
private theorem box21945_9_gram6_run0_eq : (box21945_9_gram0_right.bind (run row21945Orientation.signs 18 0x946021303210607270428132823140314321213032106172714254327132827121303210)) = box21945_9_gram6_run0 := by decide +kernel

private theorem box21945_9_gram6_run : box21945_9_gram0_right.bind (run row21945Orientation.signs 18 0x946021303210607270428132823140314321213032106172714254327132827121303210) = box21945_9_gram6_run0 :=
  box21945_9_gram6_run0_eq

private def box21945_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram6_run0 0 0 1 2 (98302039522378) false).map Grid.toRows)
private def box21945_9_gram6_left : Option (Grid 12) := box21945_9_gram6_leftRows.map Grid.ofRows
private theorem box21945_9_gram6_left_eq : splitChild? row21945Orientation.signs box21945_9_gram6_run0 0 0 1 2 (98302039522378) false = box21945_9_gram6_left := by decide +kernel

private def box21945_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_9_gram6_run0 0 0 1 2 (98302039522378) true).map Grid.toRows)
private def box21945_9_gram6_right : Option (Grid 12) := box21945_9_gram6_rightRows.map Grid.ofRows
private theorem box21945_9_gram6_right_eq : splitChild? row21945Orientation.signs box21945_9_gram6_run0 0 0 1 2 (98302039522378) true = box21945_9_gram6_right := by decide +kernel

private def box21945_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram6_left.bind (run row21945Orientation.signs 32 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a974957390437532813286719571857165715371827197619460a78491739163904363728072607265427342714261427042753284328132827182314031542173215321432150213210))).map Grid.toRows)
private def box21945_9_gram7_run0 : Option (Grid 12) := box21945_9_gram7_run0Rows.map Grid.ofRows
private theorem box21945_9_gram7_run0_eq : (box21945_9_gram6_left.bind (run row21945Orientation.signs 32 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a974957390437532813286719571857165715371827197619460a78491739163904363728072607265427342714261427042753284328132827182314031542173215321432150213210)) = box21945_9_gram7_run0 := by decide +kernel

private def box21945_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram7_run0.bind (run row21945Orientation.signs 19 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a9749573904375328132))).map Grid.toRows)
private def box21945_9_gram7_run32 : Option (Grid 12) := box21945_9_gram7_run32Rows.map Grid.ofRows
private theorem box21945_9_gram7_run32_eq : (box21945_9_gram7_run0.bind (run row21945Orientation.signs 19 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a9749573904375328132)) = box21945_9_gram7_run32 := by decide +kernel

private theorem box21945_9_gram7_run : box21945_9_gram6_left.bind (run row21945Orientation.signs 51 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a974957390437532813286719571857165715371827197619460a78491739163904363728072607265427342714261427042753284328132827182314031542173215321432150213210) = box21945_9_gram7_run32 :=
  run_from_eq row21945Orientation.signs 32 19 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a974957390437532813286719571857165715371827197619460a78491739163904363728072607265427342714261427042753284328132827182314031542173215321432150213210 box21945_9_gram7_run0_eq (box21945_9_gram7_run32_eq)

def box21945_9_gram7 : Tree 12 := .close 51 0x945354a095baa5b9a586a086a9b5a97486718571946095baa5b9a586a974957390437532813286719571857165715371827197619460a78491739163904363728072607265427342714261427042753284328132827182314031542173215321432150213210
private theorem box21945_9_gram7_checked : box21945_9_gram7.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box21945_9_gram7_run (by decide +kernel)

private def box21945_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram6_right.bind (run row21945Orientation.signs 32 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674a7839583918361839873a5739573857382738173a9639163a7438472637260728642a34271426142704275328432827185318231403173215321432121303210))).map Grid.toRows)
private def box21945_9_gram8_run0 : Option (Grid 12) := box21945_9_gram8_run0Rows.map Grid.ofRows
private theorem box21945_9_gram8_run0_eq : (box21945_9_gram6_right.bind (run row21945Orientation.signs 32 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674a7839583918361839873a5739573857382738173a9639163a7438472637260728642a34271426142704275328432827185318231403173215321432121303210)) = box21945_9_gram8_run0 := by decide +kernel

private def box21945_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_9_gram8_run0.bind (run row21945Orientation.signs 27 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674))).map Grid.toRows)
private def box21945_9_gram8_run32 : Option (Grid 12) := box21945_9_gram8_run32Rows.map Grid.ofRows
private theorem box21945_9_gram8_run32_eq : (box21945_9_gram8_run0.bind (run row21945Orientation.signs 27 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674)) = box21945_9_gram8_run32 := by decide +kernel

private theorem box21945_9_gram8_run : box21945_9_gram6_right.bind (run row21945Orientation.signs 59 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674a7839583918361839873a5739573857382738173a9639163a7438472637260728642a34271426142704275328432827185318231403173215321432121303210) = box21945_9_gram8_run32 :=
  run_from_eq row21945Orientation.signs 32 27 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674a7839583918361839873a5739573857382738173a9639163a7438472637260728642a34271426142704275328432827185318231403173215321432121303210 box21945_9_gram8_run0_eq (box21945_9_gram8_run32_eq)

def box21945_9_gram8 : Tree 12 := .close 59 0xa096a086a9b59583908398739573857380738642a5327532843298715371827197618231852121303210a5b9a286a9b57385a284a674a7839583918361839873a5739573857382738173a9639163a7438472637260728642a34271426142704275328432827185318231403173215321432121303210
private theorem box21945_9_gram8_checked : box21945_9_gram8.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box21945_9_gram8_run (by decide +kernel)

def box21945_9_gram6 : Tree 12 := .split 18 0x946021303210607270428132823140314321213032106172714254327132827121303210 1 2 (98302039522378) box21945_9_gram7 box21945_9_gram8
private theorem box21945_9_gram6_checked : box21945_9_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_9_gram6_run box21945_9_gram6_left_eq box21945_9_gram6_right_eq box21945_9_gram7_checked box21945_9_gram8_checked

def box21945_9_gram0 : Tree 12 := .split 10 0x43812130321084a6a26470642153853121403210 1 2 (88627071595493) box21945_9_gram1 box21945_9_gram6
private theorem box21945_9_gram0_checked : box21945_9_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_9_start = true :=
  Tree.checkToFrom_split_eq box21945_9_gram0_run box21945_9_gram0_left_eq box21945_9_gram0_right_eq box21945_9_gram1_checked box21945_9_gram6_checked

def box21945_9 : CoherenceTree 12 := .box box21945_9_gram0

theorem box21945_9_checked : box21945_9.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21945_9_gram0)
    box21945_9_start_eq box21945_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
