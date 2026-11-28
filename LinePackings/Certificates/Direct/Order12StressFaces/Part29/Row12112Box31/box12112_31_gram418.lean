module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram417_left.bind (run row12112Orientation.signs 3 0x613086736032))).map Grid.toRows)
private def box12112_31_gram418_run0 : Option (Grid 12) := box12112_31_gram418_run0Rows.map Grid.ofRows
private theorem box12112_31_gram418_run0_eq : (box12112_31_gram417_left.bind (run row12112Orientation.signs 3 0x613086736032)) = box12112_31_gram418_run0 := by decide +kernel

private theorem box12112_31_gram418_run : box12112_31_gram417_left.bind (run row12112Orientation.signs 3 0x613086736032) = box12112_31_gram418_run0 :=
  box12112_31_gram418_run0_eq

private def box12112_31_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram418_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram418_left : Option (Grid 12) := box12112_31_gram418_leftRows.map Grid.ofRows
private theorem box12112_31_gram418_left_eq : splitChild? row12112Orientation.signs box12112_31_gram418_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram418_left := by decide +kernel

private def box12112_31_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram418_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram418_right : Option (Grid 12) := box12112_31_gram418_rightRows.map Grid.ofRows
private theorem box12112_31_gram418_right_eq : splitChild? row12112Orientation.signs box12112_31_gram418_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram418_right := by decide +kernel

private theorem box12112_31_gram419_run : box12112_31_gram418_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram418_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram418_left

private def box12112_31_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram418_left 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram419_left : Option (Grid 12) := box12112_31_gram419_leftRows.map Grid.ofRows
private theorem box12112_31_gram419_left_eq : splitChild? row12112Orientation.signs box12112_31_gram418_left 0 0 2 3 (46133835949478) false = box12112_31_gram419_left := by decide +kernel

private def box12112_31_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram418_left 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram419_right : Option (Grid 12) := box12112_31_gram419_rightRows.map Grid.ofRows
private theorem box12112_31_gram419_right_eq : splitChild? row12112Orientation.signs box12112_31_gram418_left 0 0 2 3 (46133835949478) true = box12112_31_gram419_right := by decide +kernel

private def box12112_31_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram419_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130))).map Grid.toRows)
private def box12112_31_gram420_run0 : Option (Grid 12) := box12112_31_gram420_run0Rows.map Grid.ofRows
private theorem box12112_31_gram420_run0_eq : (box12112_31_gram419_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130)) = box12112_31_gram420_run0 := by decide +kernel

private theorem box12112_31_gram420_run : box12112_31_gram419_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130) = box12112_31_gram420_run0 :=
  box12112_31_gram420_run0_eq

private def box12112_31_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram420_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram420_left : Option (Grid 12) := box12112_31_gram420_leftRows.map Grid.ofRows
private theorem box12112_31_gram420_left_eq : splitChild? row12112Orientation.signs box12112_31_gram420_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram420_left := by decide +kernel

private def box12112_31_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram420_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram420_right : Option (Grid 12) := box12112_31_gram420_rightRows.map Grid.ofRows
private theorem box12112_31_gram420_right_eq : splitChild? row12112Orientation.signs box12112_31_gram420_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram420_right := by decide +kernel

private def box12112_31_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram420_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_31_gram421_run0 : Option (Grid 12) := box12112_31_gram421_run0Rows.map Grid.ofRows
private theorem box12112_31_gram421_run0_eq : (box12112_31_gram420_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_31_gram421_run0 := by decide +kernel

private theorem box12112_31_gram421_run : box12112_31_gram420_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_31_gram421_run0 :=
  box12112_31_gram421_run0_eq

private def box12112_31_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram421_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram421_left : Option (Grid 12) := box12112_31_gram421_leftRows.map Grid.ofRows
private theorem box12112_31_gram421_left_eq : splitChild? row12112Orientation.signs box12112_31_gram421_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram421_left := by decide +kernel

private def box12112_31_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram421_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram421_right : Option (Grid 12) := box12112_31_gram421_rightRows.map Grid.ofRows
private theorem box12112_31_gram421_right_eq : splitChild? row12112Orientation.signs box12112_31_gram421_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram421_right := by decide +kernel

private def box12112_31_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram421_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632))).map Grid.toRows)
private def box12112_31_gram422_run0 : Option (Grid 12) := box12112_31_gram422_run0Rows.map Grid.ofRows
private theorem box12112_31_gram422_run0_eq : (box12112_31_gram421_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632)) = box12112_31_gram422_run0 := by decide +kernel

private theorem box12112_31_gram422_run : box12112_31_gram421_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632) = box12112_31_gram422_run0 :=
  box12112_31_gram422_run0_eq

def box12112_31_gram422 : Tree 12 := .close 9 0x829692859563938293629286658253828632
private theorem box12112_31_gram422_checked : box12112_31_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram422_run (by decide +kernel)

private def box12112_31_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram421_right.bind (run row12112Orientation.signs 27 0x928692767683864343824281843143214296648184316480431084314031431092634031928343819286936572836582538286328132))).map Grid.toRows)
private def box12112_31_gram423_run0 : Option (Grid 12) := box12112_31_gram423_run0Rows.map Grid.ofRows
private theorem box12112_31_gram423_run0_eq : (box12112_31_gram421_right.bind (run row12112Orientation.signs 27 0x928692767683864343824281843143214296648184316480431084314031431092634031928343819286936572836582538286328132)) = box12112_31_gram423_run0 := by decide +kernel

private theorem box12112_31_gram423_run : box12112_31_gram421_right.bind (run row12112Orientation.signs 27 0x928692767683864343824281843143214296648184316480431084314031431092634031928343819286936572836582538286328132) = box12112_31_gram423_run0 :=
  box12112_31_gram423_run0_eq

def box12112_31_gram423 : Tree 12 := .close 27 0x928692767683864343824281843143214296648184316480431084314031431092634031928343819286936572836582538286328132
private theorem box12112_31_gram423_checked : box12112_31_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram423_run (by decide +kernel)

def box12112_31_gram421 : Tree 12 := .split 1 0x6532 2 8 (-108857933793625) box12112_31_gram422 box12112_31_gram423
private theorem box12112_31_gram421_checked : box12112_31_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram421_run box12112_31_gram421_left_eq box12112_31_gram421_right_eq box12112_31_gram422_checked box12112_31_gram423_checked

private def box12112_31_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram420_right.bind (run row12112Orientation.signs 8 0x936243109286b3767683863261324031))).map Grid.toRows)
private def box12112_31_gram424_run0 : Option (Grid 12) := box12112_31_gram424_run0Rows.map Grid.ofRows
private theorem box12112_31_gram424_run0_eq : (box12112_31_gram420_right.bind (run row12112Orientation.signs 8 0x936243109286b3767683863261324031)) = box12112_31_gram424_run0 := by decide +kernel

private theorem box12112_31_gram424_run : box12112_31_gram420_right.bind (run row12112Orientation.signs 8 0x936243109286b3767683863261324031) = box12112_31_gram424_run0 :=
  box12112_31_gram424_run0_eq

private def box12112_31_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram424_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram424_left : Option (Grid 12) := box12112_31_gram424_leftRows.map Grid.ofRows
private theorem box12112_31_gram424_left_eq : splitChild? row12112Orientation.signs box12112_31_gram424_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram424_left := by decide +kernel

private def box12112_31_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram424_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram424_right : Option (Grid 12) := box12112_31_gram424_rightRows.map Grid.ofRows
private theorem box12112_31_gram424_right_eq : splitChild? row12112Orientation.signs box12112_31_gram424_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram424_right := by decide +kernel

private def box12112_31_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram424_left.bind (run row12112Orientation.signs 15 0xb26384539582b3724031431040319283438192867283b263538286328132))).map Grid.toRows)
private def box12112_31_gram425_run0 : Option (Grid 12) := box12112_31_gram425_run0Rows.map Grid.ofRows
private theorem box12112_31_gram425_run0_eq : (box12112_31_gram424_left.bind (run row12112Orientation.signs 15 0xb26384539582b3724031431040319283438192867283b263538286328132)) = box12112_31_gram425_run0 := by decide +kernel

private theorem box12112_31_gram425_run : box12112_31_gram424_left.bind (run row12112Orientation.signs 15 0xb26384539582b3724031431040319283438192867283b263538286328132) = box12112_31_gram425_run0 :=
  box12112_31_gram425_run0_eq

private def box12112_31_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram425_run0 0 0 2 3 (38279970038734) false).map Grid.toRows)
private def box12112_31_gram425_left : Option (Grid 12) := box12112_31_gram425_leftRows.map Grid.ofRows
private theorem box12112_31_gram425_left_eq : splitChild? row12112Orientation.signs box12112_31_gram425_run0 0 0 2 3 (38279970038734) false = box12112_31_gram425_left := by decide +kernel

private def box12112_31_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram425_run0 0 0 2 3 (38279970038734) true).map Grid.toRows)
private def box12112_31_gram425_right : Option (Grid 12) := box12112_31_gram425_rightRows.map Grid.ofRows
private theorem box12112_31_gram425_right_eq : splitChild? row12112Orientation.signs box12112_31_gram425_run0 0 0 2 3 (38279970038734) true = box12112_31_gram425_right := by decide +kernel

private def box12112_31_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram425_left.bind (run row12112Orientation.signs 32 0x643163216184846343b2b372b432648142814231849043104296908684938073b263b37293629062903270324381405164805496928672839563b2639263516384535382b37293628632653281326132513260325032648021304310))).map Grid.toRows)
private def box12112_31_gram426_run0 : Option (Grid 12) := box12112_31_gram426_run0Rows.map Grid.ofRows
private theorem box12112_31_gram426_run0_eq : (box12112_31_gram425_left.bind (run row12112Orientation.signs 32 0x643163216184846343b2b372b432648142814231849043104296908684938073b263b37293629062903270324381405164805496928672839563b2639263516384535382b37293628632653281326132513260325032648021304310)) = box12112_31_gram426_run0 := by decide +kernel

private def box12112_31_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram426_run0.bind (run row12112Orientation.signs 14 0x643163216184846343b2b372b4326481428142318490431042969086))).map Grid.toRows)
private def box12112_31_gram426_run32 : Option (Grid 12) := box12112_31_gram426_run32Rows.map Grid.ofRows
private theorem box12112_31_gram426_run32_eq : (box12112_31_gram426_run0.bind (run row12112Orientation.signs 14 0x643163216184846343b2b372b4326481428142318490431042969086)) = box12112_31_gram426_run32 := by decide +kernel

private theorem box12112_31_gram426_run : box12112_31_gram425_left.bind (run row12112Orientation.signs 46 0x643163216184846343b2b372b432648142814231849043104296908684938073b263b37293629062903270324381405164805496928672839563b2639263516384535382b37293628632653281326132513260325032648021304310) = box12112_31_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x643163216184846343b2b372b432648142814231849043104296908684938073b263b37293629062903270324381405164805496928672839563b2639263516384535382b37293628632653281326132513260325032648021304310 box12112_31_gram426_run0_eq (box12112_31_gram426_run32_eq)

def box12112_31_gram426 : Tree 12 := .close 46 0x643163216184846343b2b372b432648142814231849043104296908684938073b263b37293629062903270324381405164805496928672839563b2639263516384535382b37293628632653281326132513260325032648021304310
private theorem box12112_31_gram426_checked : box12112_31_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram426_run (by decide +kernel)

private def box12112_31_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram425_right.bind (run row12112Orientation.signs 16 0x8641843143216480429692868073845353828632813261327032603264802130))).map Grid.toRows)
private def box12112_31_gram427_run0 : Option (Grid 12) := box12112_31_gram427_run0Rows.map Grid.ofRows
private theorem box12112_31_gram427_run0_eq : (box12112_31_gram425_right.bind (run row12112Orientation.signs 16 0x8641843143216480429692868073845353828632813261327032603264802130)) = box12112_31_gram427_run0 := by decide +kernel

private theorem box12112_31_gram427_run : box12112_31_gram425_right.bind (run row12112Orientation.signs 16 0x8641843143216480429692868073845353828632813261327032603264802130) = box12112_31_gram427_run0 :=
  box12112_31_gram427_run0_eq

def box12112_31_gram427 : Tree 12 := .close 16 0x8641843143216480429692868073845353828632813261327032603264802130
private theorem box12112_31_gram427_checked : box12112_31_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram427_run (by decide +kernel)

def box12112_31_gram425 : Tree 12 := .split 15 0xb26384539582b3724031431040319283438192867283b263538286328132 2 3 (38279970038734) box12112_31_gram426 box12112_31_gram427
private theorem box12112_31_gram425_checked : box12112_31_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram425_run box12112_31_gram425_left_eq box12112_31_gram425_right_eq box12112_31_gram426_checked box12112_31_gram427_checked

private def box12112_31_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram424_right.bind (run row12112Orientation.signs 32 0x816481636143648243828432843142314310426343b26431423140314310429643b2b4326481428184314231403164804310b3874296b873b863b263403164804310b387b873b8634031b387b873b86392638453b3724381b2764285768392837283b263538286328132))).map Grid.toRows)
private def box12112_31_gram428_run0 : Option (Grid 12) := box12112_31_gram428_run0Rows.map Grid.ofRows
private theorem box12112_31_gram428_run0_eq : (box12112_31_gram424_right.bind (run row12112Orientation.signs 32 0x816481636143648243828432843142314310426343b26431423140314310429643b2b4326481428184314231403164804310b3874296b873b863b263403164804310b387b873b8634031b387b873b86392638453b3724381b2764285768392837283b263538286328132)) = box12112_31_gram428_run0 := by decide +kernel

private def box12112_31_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram428_run0.bind (run row12112Orientation.signs 21 0x816481636143648243828432843142314310426343b26431423140314310429643b2b432648142818431))).map Grid.toRows)
private def box12112_31_gram428_run32 : Option (Grid 12) := box12112_31_gram428_run32Rows.map Grid.ofRows
private theorem box12112_31_gram428_run32_eq : (box12112_31_gram428_run0.bind (run row12112Orientation.signs 21 0x816481636143648243828432843142314310426343b26431423140314310429643b2b432648142818431)) = box12112_31_gram428_run32 := by decide +kernel

private theorem box12112_31_gram428_run : box12112_31_gram424_right.bind (run row12112Orientation.signs 53 0x816481636143648243828432843142314310426343b26431423140314310429643b2b4326481428184314231403164804310b3874296b873b863b263403164804310b387b873b8634031b387b873b86392638453b3724381b2764285768392837283b263538286328132) = box12112_31_gram428_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x816481636143648243828432843142314310426343b26431423140314310429643b2b4326481428184314231403164804310b3874296b873b863b263403164804310b387b873b8634031b387b873b86392638453b3724381b2764285768392837283b263538286328132 box12112_31_gram428_run0_eq (box12112_31_gram428_run32_eq)

def box12112_31_gram428 : Tree 12 := .close 53 0x816481636143648243828432843142314310426343b26431423140314310429643b2b4326481428184314231403164804310b3874296b873b863b263403164804310b387b873b8634031b387b873b86392638453b3724381b2764285768392837283b263538286328132
private theorem box12112_31_gram428_checked : box12112_31_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram428_run (by decide +kernel)

def box12112_31_gram424 : Tree 12 := .split 8 0x936243109286b3767683863261324031 2 8 (-108857933793625) box12112_31_gram425 box12112_31_gram428
private theorem box12112_31_gram424_checked : box12112_31_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram424_run box12112_31_gram424_left_eq box12112_31_gram424_right_eq box12112_31_gram425_checked box12112_31_gram428_checked

def box12112_31_gram420 : Tree 12 := .split 6 0x438181328163863261322130 3 6 (-59778102485298) box12112_31_gram421 box12112_31_gram424
private theorem box12112_31_gram420_checked : box12112_31_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram420_run box12112_31_gram420_left_eq box12112_31_gram420_right_eq box12112_31_gram421_checked box12112_31_gram424_checked

private def box12112_31_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram419_right.bind (run row12112Orientation.signs 4 0x7132927172832130))).map Grid.toRows)
private def box12112_31_gram429_run0 : Option (Grid 12) := box12112_31_gram429_run0Rows.map Grid.ofRows
private theorem box12112_31_gram429_run0_eq : (box12112_31_gram419_right.bind (run row12112Orientation.signs 4 0x7132927172832130)) = box12112_31_gram429_run0 := by decide +kernel

private theorem box12112_31_gram429_run : box12112_31_gram419_right.bind (run row12112Orientation.signs 4 0x7132927172832130) = box12112_31_gram429_run0 :=
  box12112_31_gram429_run0_eq

private def box12112_31_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram429_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram429_left : Option (Grid 12) := box12112_31_gram429_leftRows.map Grid.ofRows
private theorem box12112_31_gram429_left_eq : splitChild? row12112Orientation.signs box12112_31_gram429_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram429_left := by decide +kernel

private def box12112_31_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram429_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram429_right : Option (Grid 12) := box12112_31_gram429_rightRows.map Grid.ofRows
private theorem box12112_31_gram429_right_eq : splitChild? row12112Orientation.signs box12112_31_gram429_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram429_right := by decide +kernel

private def box12112_31_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram429_left.bind (run row12112Orientation.signs 5 0x81639362863265326132))).map Grid.toRows)
private def box12112_31_gram430_run0 : Option (Grid 12) := box12112_31_gram430_run0Rows.map Grid.ofRows
private theorem box12112_31_gram430_run0_eq : (box12112_31_gram429_left.bind (run row12112Orientation.signs 5 0x81639362863265326132)) = box12112_31_gram430_run0 := by decide +kernel

private theorem box12112_31_gram430_run : box12112_31_gram429_left.bind (run row12112Orientation.signs 5 0x81639362863265326132) = box12112_31_gram430_run0 :=
  box12112_31_gram430_run0_eq

private def box12112_31_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram430_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram430_left : Option (Grid 12) := box12112_31_gram430_leftRows.map Grid.ofRows
private theorem box12112_31_gram430_left_eq : splitChild? row12112Orientation.signs box12112_31_gram430_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram430_left := by decide +kernel

private def box12112_31_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram430_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram430_right : Option (Grid 12) := box12112_31_gram430_rightRows.map Grid.ofRows
private theorem box12112_31_gram430_right_eq : splitChild? row12112Orientation.signs box12112_31_gram430_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram430_right := by decide +kernel

private def box12112_31_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram430_left.bind (run row12112Orientation.signs 9 0x829692639362927192867283918286328132))).map Grid.toRows)
private def box12112_31_gram431_run0 : Option (Grid 12) := box12112_31_gram431_run0Rows.map Grid.ofRows
private theorem box12112_31_gram431_run0_eq : (box12112_31_gram430_left.bind (run row12112Orientation.signs 9 0x829692639362927192867283918286328132)) = box12112_31_gram431_run0 := by decide +kernel

private theorem box12112_31_gram431_run : box12112_31_gram430_left.bind (run row12112Orientation.signs 9 0x829692639362927192867283918286328132) = box12112_31_gram431_run0 :=
  box12112_31_gram431_run0_eq

def box12112_31_gram431 : Tree 12 := .close 9 0x829692639362927192867283918286328132
private theorem box12112_31_gram431_checked : box12112_31_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram430_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram431_run (by decide +kernel)

private def box12112_31_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram430_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632))).map Grid.toRows)
private def box12112_31_gram432_run0 : Option (Grid 12) := box12112_31_gram432_run0Rows.map Grid.ofRows
private theorem box12112_31_gram432_run0_eq : (box12112_31_gram430_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632)) = box12112_31_gram432_run0 := by decide +kernel

private theorem box12112_31_gram432_run : box12112_31_gram430_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632) = box12112_31_gram432_run0 :=
  box12112_31_gram432_run0_eq

def box12112_31_gram432 : Tree 12 := .close 11 0x92769285956395829382928676839283728353828632
private theorem box12112_31_gram432_checked : box12112_31_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram430_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram432_run (by decide +kernel)

def box12112_31_gram430 : Tree 12 := .split 5 0x81639362863265326132 2 8 (-108857933793625) box12112_31_gram431 box12112_31_gram432
private theorem box12112_31_gram430_checked : box12112_31_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram430_run box12112_31_gram430_left_eq box12112_31_gram430_right_eq box12112_31_gram431_checked box12112_31_gram432_checked

private def box12112_31_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram429_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_31_gram433_run0 : Option (Grid 12) := box12112_31_gram433_run0Rows.map Grid.ofRows
private theorem box12112_31_gram433_run0_eq : (box12112_31_gram429_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_31_gram433_run0 := by decide +kernel

private theorem box12112_31_gram433_run : box12112_31_gram429_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_31_gram433_run0 :=
  box12112_31_gram433_run0_eq

private def box12112_31_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram433_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram433_left : Option (Grid 12) := box12112_31_gram433_leftRows.map Grid.ofRows
private theorem box12112_31_gram433_left_eq : splitChild? row12112Orientation.signs box12112_31_gram433_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram433_left := by decide +kernel

private def box12112_31_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram433_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram433_right : Option (Grid 12) := box12112_31_gram433_rightRows.map Grid.ofRows
private theorem box12112_31_gram433_right_eq : splitChild? row12112Orientation.signs box12112_31_gram433_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram433_right := by decide +kernel

private def box12112_31_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram433_left.bind (run row12112Orientation.signs 5 0x91727132928672838632))).map Grid.toRows)
private def box12112_31_gram434_run0 : Option (Grid 12) := box12112_31_gram434_run0Rows.map Grid.ofRows
private theorem box12112_31_gram434_run0_eq : (box12112_31_gram433_left.bind (run row12112Orientation.signs 5 0x91727132928672838632)) = box12112_31_gram434_run0 := by decide +kernel

private theorem box12112_31_gram434_run : box12112_31_gram433_left.bind (run row12112Orientation.signs 5 0x91727132928672838632) = box12112_31_gram434_run0 :=
  box12112_31_gram434_run0_eq

private def box12112_31_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram434_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram434_left : Option (Grid 12) := box12112_31_gram434_leftRows.map Grid.ofRows
private theorem box12112_31_gram434_left_eq : splitChild? row12112Orientation.signs box12112_31_gram434_run0 0 0 2 3 (53987701860222) false = box12112_31_gram434_left := by decide +kernel

private def box12112_31_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram434_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram434_right : Option (Grid 12) := box12112_31_gram434_rightRows.map Grid.ofRows
private theorem box12112_31_gram434_right_eq : splitChild? row12112Orientation.signs box12112_31_gram434_run0 0 0 2 3 (53987701860222) true = box12112_31_gram434_right := by decide +kernel

private def box12112_31_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram434_left.bind (run row12112Orientation.signs 11 0x82969285956365825382956293628632653292712130))).map Grid.toRows)
private def box12112_31_gram435_run0 : Option (Grid 12) := box12112_31_gram435_run0Rows.map Grid.ofRows
private theorem box12112_31_gram435_run0_eq : (box12112_31_gram434_left.bind (run row12112Orientation.signs 11 0x82969285956365825382956293628632653292712130)) = box12112_31_gram435_run0 := by decide +kernel

private theorem box12112_31_gram435_run : box12112_31_gram434_left.bind (run row12112Orientation.signs 11 0x82969285956365825382956293628632653292712130) = box12112_31_gram435_run0 :=
  box12112_31_gram435_run0_eq

def box12112_31_gram435 : Tree 12 := .close 11 0x82969285956365825382956293628632653292712130
private theorem box12112_31_gram435_checked : box12112_31_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram434_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram435_run (by decide +kernel)

private def box12112_31_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram434_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130))).map Grid.toRows)
private def box12112_31_gram436_run0 : Option (Grid 12) := box12112_31_gram436_run0Rows.map Grid.ofRows
private theorem box12112_31_gram436_run0_eq : (box12112_31_gram434_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130)) = box12112_31_gram436_run0 := by decide +kernel

private theorem box12112_31_gram436_run : box12112_31_gram434_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130) = box12112_31_gram436_run0 :=
  box12112_31_gram436_run0_eq

def box12112_31_gram436 : Tree 12 := .close 11 0x92769285768395635382956293628632653292712130
private theorem box12112_31_gram436_checked : box12112_31_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram434_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram436_run (by decide +kernel)

def box12112_31_gram434 : Tree 12 := .split 5 0x91727132928672838632 2 3 (53987701860222) box12112_31_gram435 box12112_31_gram436
private theorem box12112_31_gram434_checked : box12112_31_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram434_run box12112_31_gram434_left_eq box12112_31_gram434_right_eq box12112_31_gram435_checked box12112_31_gram436_checked

private def box12112_31_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram433_right.bind (run row12112Orientation.signs 5 0x95829286928365828632))).map Grid.toRows)
private def box12112_31_gram437_run0 : Option (Grid 12) := box12112_31_gram437_run0Rows.map Grid.ofRows
private theorem box12112_31_gram437_run0_eq : (box12112_31_gram433_right.bind (run row12112Orientation.signs 5 0x95829286928365828632)) = box12112_31_gram437_run0 := by decide +kernel

private theorem box12112_31_gram437_run : box12112_31_gram433_right.bind (run row12112Orientation.signs 5 0x95829286928365828632) = box12112_31_gram437_run0 :=
  box12112_31_gram437_run0_eq

private def box12112_31_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram437_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram437_left : Option (Grid 12) := box12112_31_gram437_leftRows.map Grid.ofRows
private theorem box12112_31_gram437_left_eq : splitChild? row12112Orientation.signs box12112_31_gram437_run0 0 0 2 3 (53987701860222) false = box12112_31_gram437_left := by decide +kernel

private def box12112_31_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram437_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram437_right : Option (Grid 12) := box12112_31_gram437_rightRows.map Grid.ofRows
private theorem box12112_31_gram437_right_eq : splitChild? row12112Orientation.signs box12112_31_gram437_run0 0 0 2 3 (53987701860222) true = box12112_31_gram437_right := by decide +kernel

private def box12112_31_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram437_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130))).map Grid.toRows)
private def box12112_31_gram438_run0 : Option (Grid 12) := box12112_31_gram438_run0Rows.map Grid.ofRows
private theorem box12112_31_gram438_run0_eq : (box12112_31_gram437_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130)) = box12112_31_gram438_run0 := by decide +kernel

private theorem box12112_31_gram438_run : box12112_31_gram437_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130) = box12112_31_gram438_run0 :=
  box12112_31_gram438_run0_eq

def box12112_31_gram438 : Tree 12 := .close 13 0x9184849391829362438184619286926393628632813261322130
private theorem box12112_31_gram438_checked : box12112_31_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram438_run (by decide +kernel)

private def box12112_31_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram437_right.bind (run row12112Orientation.signs 9 0x986286528296928595635382936286326532))).map Grid.toRows)
private def box12112_31_gram439_run0 : Option (Grid 12) := box12112_31_gram439_run0Rows.map Grid.ofRows
private theorem box12112_31_gram439_run0_eq : (box12112_31_gram437_right.bind (run row12112Orientation.signs 9 0x986286528296928595635382936286326532)) = box12112_31_gram439_run0 := by decide +kernel

private theorem box12112_31_gram439_run : box12112_31_gram437_right.bind (run row12112Orientation.signs 9 0x986286528296928595635382936286326532) = box12112_31_gram439_run0 :=
  box12112_31_gram439_run0_eq

def box12112_31_gram439 : Tree 12 := .close 9 0x986286528296928595635382936286326532
private theorem box12112_31_gram439_checked : box12112_31_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram439_run (by decide +kernel)

def box12112_31_gram437 : Tree 12 := .split 5 0x95829286928365828632 2 3 (53987701860222) box12112_31_gram438 box12112_31_gram439
private theorem box12112_31_gram437_checked : box12112_31_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram437_run box12112_31_gram437_left_eq box12112_31_gram437_right_eq box12112_31_gram438_checked box12112_31_gram439_checked

def box12112_31_gram433 : Tree 12 := .split 1 0x9362 2 8 (-108857933793625) box12112_31_gram434 box12112_31_gram437
private theorem box12112_31_gram433_checked : box12112_31_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram433_run box12112_31_gram433_left_eq box12112_31_gram433_right_eq box12112_31_gram434_checked box12112_31_gram437_checked

def box12112_31_gram429 : Tree 12 := .split 4 0x7132927172832130 3 6 (-59778102485298) box12112_31_gram430 box12112_31_gram433
private theorem box12112_31_gram429_checked : box12112_31_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram429_run box12112_31_gram429_left_eq box12112_31_gram429_right_eq box12112_31_gram430_checked box12112_31_gram433_checked

def box12112_31_gram419 : Tree 12 := .split 0 0x0 2 3 (46133835949478) box12112_31_gram420 box12112_31_gram429
private theorem box12112_31_gram419_checked : box12112_31_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram419_run box12112_31_gram419_left_eq box12112_31_gram419_right_eq box12112_31_gram420_checked box12112_31_gram429_checked

private def box12112_31_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram418_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram440_run0 : Option (Grid 12) := box12112_31_gram440_run0Rows.map Grid.ofRows
private theorem box12112_31_gram440_run0_eq : (box12112_31_gram418_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram440_run0 := by decide +kernel

private theorem box12112_31_gram440_run : box12112_31_gram418_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram440_run0 :=
  box12112_31_gram440_run0_eq

private def box12112_31_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram440_run0 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram440_left : Option (Grid 12) := box12112_31_gram440_leftRows.map Grid.ofRows
private theorem box12112_31_gram440_left_eq : splitChild? row12112Orientation.signs box12112_31_gram440_run0 0 0 2 3 (46133835949478) false = box12112_31_gram440_left := by decide +kernel

private def box12112_31_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram440_run0 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram440_right : Option (Grid 12) := box12112_31_gram440_rightRows.map Grid.ofRows
private theorem box12112_31_gram440_right_eq : splitChild? row12112Orientation.signs box12112_31_gram440_run0 0 0 2 3 (46133835949478) true = box12112_31_gram440_right := by decide +kernel

private def box12112_31_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram440_left.bind (run row12112Orientation.signs 29 0x81646483816386436143438284326184648342634382648184314231431042964031648043104031438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_31_gram441_run0 : Option (Grid 12) := box12112_31_gram441_run0Rows.map Grid.ofRows
private theorem box12112_31_gram441_run0_eq : (box12112_31_gram440_left.bind (run row12112Orientation.signs 29 0x81646483816386436143438284326184648342634382648184314231431042964031648043104031438192839362813292868163863261322130)) = box12112_31_gram441_run0 := by decide +kernel

private theorem box12112_31_gram441_run : box12112_31_gram440_left.bind (run row12112Orientation.signs 29 0x81646483816386436143438284326184648342634382648184314231431042964031648043104031438192839362813292868163863261322130) = box12112_31_gram441_run0 :=
  box12112_31_gram441_run0_eq

def box12112_31_gram441 : Tree 12 := .close 29 0x81646483816386436143438284326184648342634382648184314231431042964031648043104031438192839362813292868163863261322130
private theorem box12112_31_gram441_checked : box12112_31_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram441_run (by decide +kernel)

private def box12112_31_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram440_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_31_gram442_run0 : Option (Grid 12) := box12112_31_gram442_run0Rows.map Grid.ofRows
private theorem box12112_31_gram442_run0_eq : (box12112_31_gram440_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130)) = box12112_31_gram442_run0 := by decide +kernel

private theorem box12112_31_gram442_run : box12112_31_gram440_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130) = box12112_31_gram442_run0 :=
  box12112_31_gram442_run0_eq

def box12112_31_gram442 : Tree 12 := .close 11 0x43626432428184314321431042104031438181322130
private theorem box12112_31_gram442_checked : box12112_31_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram442_run (by decide +kernel)

def box12112_31_gram440 : Tree 12 := .split 1 0x4285 2 3 (46133835949478) box12112_31_gram441 box12112_31_gram442
private theorem box12112_31_gram440_checked : box12112_31_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram440_run box12112_31_gram440_left_eq box12112_31_gram440_right_eq box12112_31_gram441_checked box12112_31_gram442_checked

def box12112_31_gram418 : Tree 12 := .split 3 0x613086736032 2 8 (-97653386698534) box12112_31_gram419 box12112_31_gram440
theorem box12112_31_gram418_checked : box12112_31_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram418_run box12112_31_gram418_left_eq box12112_31_gram418_right_eq box12112_31_gram419_checked box12112_31_gram440_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
