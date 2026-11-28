module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram381_left.bind (run row12112Orientation.signs 4 0x6130867365326032))).map Grid.toRows)
private def box12112_28_gram382_run0 : Option (Grid 12) := box12112_28_gram382_run0Rows.map Grid.ofRows
private theorem box12112_28_gram382_run0_eq : (box12112_28_gram381_left.bind (run row12112Orientation.signs 4 0x6130867365326032)) = box12112_28_gram382_run0 := by decide +kernel

private theorem box12112_28_gram382_run : box12112_28_gram381_left.bind (run row12112Orientation.signs 4 0x6130867365326032) = box12112_28_gram382_run0 :=
  box12112_28_gram382_run0_eq

private def box12112_28_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram382_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram382_left : Option (Grid 12) := box12112_28_gram382_leftRows.map Grid.ofRows
private theorem box12112_28_gram382_left_eq : splitChild? row12112Orientation.signs box12112_28_gram382_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram382_left := by decide +kernel

private def box12112_28_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram382_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram382_right : Option (Grid 12) := box12112_28_gram382_rightRows.map Grid.ofRows
private theorem box12112_28_gram382_right_eq : splitChild? row12112Orientation.signs box12112_28_gram382_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram382_right := by decide +kernel

private theorem box12112_28_gram383_run : box12112_28_gram382_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram382_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram382_left

private def box12112_28_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram382_left 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram383_left : Option (Grid 12) := box12112_28_gram383_leftRows.map Grid.ofRows
private theorem box12112_28_gram383_left_eq : splitChild? row12112Orientation.signs box12112_28_gram382_left 0 0 2 3 (44589032599919) false = box12112_28_gram383_left := by decide +kernel

private def box12112_28_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram382_left 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram383_right : Option (Grid 12) := box12112_28_gram383_rightRows.map Grid.ofRows
private theorem box12112_28_gram383_right_eq : splitChild? row12112Orientation.signs box12112_28_gram382_left 0 0 2 3 (44589032599919) true = box12112_28_gram383_right := by decide +kernel

private def box12112_28_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram383_left.bind (run row12112Orientation.signs 8 0x43818132728381635162863261322130))).map Grid.toRows)
private def box12112_28_gram384_run0 : Option (Grid 12) := box12112_28_gram384_run0Rows.map Grid.ofRows
private theorem box12112_28_gram384_run0_eq : (box12112_28_gram383_left.bind (run row12112Orientation.signs 8 0x43818132728381635162863261322130)) = box12112_28_gram384_run0 := by decide +kernel

private theorem box12112_28_gram384_run : box12112_28_gram383_left.bind (run row12112Orientation.signs 8 0x43818132728381635162863261322130) = box12112_28_gram384_run0 :=
  box12112_28_gram384_run0_eq

private def box12112_28_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram384_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram384_left : Option (Grid 12) := box12112_28_gram384_leftRows.map Grid.ofRows
private theorem box12112_28_gram384_left_eq : splitChild? row12112Orientation.signs box12112_28_gram384_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram384_left := by decide +kernel

private def box12112_28_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram384_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram384_right : Option (Grid 12) := box12112_28_gram384_rightRows.map Grid.ofRows
private theorem box12112_28_gram384_right_eq : splitChild? row12112Orientation.signs box12112_28_gram384_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram384_right := by decide +kernel

private def box12112_28_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram384_left.bind (run row12112Orientation.signs 7 0x4310936240319286653261326032))).map Grid.toRows)
private def box12112_28_gram385_run0 : Option (Grid 12) := box12112_28_gram385_run0Rows.map Grid.ofRows
private theorem box12112_28_gram385_run0_eq : (box12112_28_gram384_left.bind (run row12112Orientation.signs 7 0x4310936240319286653261326032)) = box12112_28_gram385_run0 := by decide +kernel

private theorem box12112_28_gram385_run : box12112_28_gram384_left.bind (run row12112Orientation.signs 7 0x4310936240319286653261326032) = box12112_28_gram385_run0 :=
  box12112_28_gram385_run0_eq

private def box12112_28_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram385_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram385_left : Option (Grid 12) := box12112_28_gram385_leftRows.map Grid.ofRows
private theorem box12112_28_gram385_left_eq : splitChild? row12112Orientation.signs box12112_28_gram385_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram385_left := by decide +kernel

private def box12112_28_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram385_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram385_right : Option (Grid 12) := box12112_28_gram385_rightRows.map Grid.ofRows
private theorem box12112_28_gram385_right_eq : splitChild? row12112Orientation.signs box12112_28_gram385_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram385_right := by decide +kernel

private def box12112_28_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram385_left.bind (run row12112Orientation.signs 13 0x9276768386928652659895869286928572839563658253828632))).map Grid.toRows)
private def box12112_28_gram386_run0 : Option (Grid 12) := box12112_28_gram386_run0Rows.map Grid.ofRows
private theorem box12112_28_gram386_run0_eq : (box12112_28_gram385_left.bind (run row12112Orientation.signs 13 0x9276768386928652659895869286928572839563658253828632)) = box12112_28_gram386_run0 := by decide +kernel

private theorem box12112_28_gram386_run : box12112_28_gram385_left.bind (run row12112Orientation.signs 13 0x9276768386928652659895869286928572839563658253828632) = box12112_28_gram386_run0 :=
  box12112_28_gram386_run0_eq

def box12112_28_gram386 : Tree 12 := .close 13 0x9276768386928652659895869286928572839563658253828632
private theorem box12112_28_gram386_checked : box12112_28_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram385_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram386_run (by decide +kernel)

private def box12112_28_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram385_right.bind (run row12112Orientation.signs 25 0x8164648384638163438242818431432142966194648184316480431092859563403191824381928684536582538286328132))).map Grid.toRows)
private def box12112_28_gram387_run0 : Option (Grid 12) := box12112_28_gram387_run0Rows.map Grid.ofRows
private theorem box12112_28_gram387_run0_eq : (box12112_28_gram385_right.bind (run row12112Orientation.signs 25 0x8164648384638163438242818431432142966194648184316480431092859563403191824381928684536582538286328132)) = box12112_28_gram387_run0 := by decide +kernel

private theorem box12112_28_gram387_run : box12112_28_gram385_right.bind (run row12112Orientation.signs 25 0x8164648384638163438242818431432142966194648184316480431092859563403191824381928684536582538286328132) = box12112_28_gram387_run0 :=
  box12112_28_gram387_run0_eq

def box12112_28_gram387 : Tree 12 := .close 25 0x8164648384638163438242818431432142966194648184316480431092859563403191824381928684536582538286328132
private theorem box12112_28_gram387_checked : box12112_28_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram387_run (by decide +kernel)

def box12112_28_gram385 : Tree 12 := .split 7 0x4310936240319286653261326032 2 8 (-107688636678230) box12112_28_gram386 box12112_28_gram387
private theorem box12112_28_gram385_checked : box12112_28_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram385_run box12112_28_gram385_left_eq box12112_28_gram385_right_eq box12112_28_gram386_checked box12112_28_gram387_checked

private def box12112_28_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram384_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031))).map Grid.toRows)
private def box12112_28_gram388_run0 : Option (Grid 12) := box12112_28_gram388_run0Rows.map Grid.ofRows
private theorem box12112_28_gram388_run0_eq : (box12112_28_gram384_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031)) = box12112_28_gram388_run0 := by decide +kernel

private theorem box12112_28_gram388_run : box12112_28_gram384_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b3724310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031) = box12112_28_gram388_run0 :=
  box12112_28_gram388_run0_eq

private def box12112_28_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram388_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram388_left : Option (Grid 12) := box12112_28_gram388_leftRows.map Grid.ofRows
private theorem box12112_28_gram388_left_eq : splitChild? row12112Orientation.signs box12112_28_gram388_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram388_left := by decide +kernel

private def box12112_28_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram388_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram388_right : Option (Grid 12) := box12112_28_gram388_rightRows.map Grid.ofRows
private theorem box12112_28_gram388_right_eq : splitChild? row12112Orientation.signs box12112_28_gram388_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram388_right := by decide +kernel

private def box12112_28_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram388_left.bind (run row12112Orientation.signs 32 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b37240316480431054964296b2638453b372403164804310b263b372403191839563b263516384539582b372936265325132438192867283b26351635382b37286328132))).map Grid.toRows)
private def box12112_28_gram389_run0 : Option (Grid 12) := box12112_28_gram389_run0Rows.map Grid.ofRows
private theorem box12112_28_gram389_run0_eq : (box12112_28_gram388_left.bind (run row12112Orientation.signs 32 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b37240316480431054964296b2638453b372403164804310b263b372403191839563b263516384539582b372936265325132438192867283b26351635382b37286328132)) = box12112_28_gram389_run0 := by decide +kernel

private def box12112_28_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram389_run0.bind (run row12112Orientation.signs 32 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b3724031))).map Grid.toRows)
private def box12112_28_gram389_run32 : Option (Grid 12) := box12112_28_gram389_run32Rows.map Grid.ofRows
private theorem box12112_28_gram389_run32_eq : (box12112_28_gram389_run0.bind (run row12112Orientation.signs 32 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b3724031)) = box12112_28_gram389_run32 := by decide +kernel

private def box12112_28_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram389_run32.bind (run row12112Orientation.signs 26 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba))).map Grid.toRows)
private def box12112_28_gram389_run64 : Option (Grid 12) := box12112_28_gram389_run64Rows.map Grid.ofRows
private theorem box12112_28_gram389_run64_eq : (box12112_28_gram389_run32.bind (run row12112Orientation.signs 26 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba)) = box12112_28_gram389_run64 := by decide +kernel

private theorem box12112_28_gram389_run : box12112_28_gram388_left.bind (run row12112Orientation.signs 90 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b37240316480431054964296b2638453b372403164804310b263b372403191839563b263516384539582b372936265325132438192867283b26351635382b37286328132) = box12112_28_gram389_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b37240316480431054964296b2638453b372403164804310b263b372403191839563b263516384539582b372936265325132438192867283b26351635382b37286328132 box12112_28_gram389_run0_eq (run_from_eq row12112Orientation.signs 32 26 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b3724031 box12112_28_gram389_run32_eq (box12112_28_gram389_run64_eq))

def box12112_28_gram389 : Tree 12 := .close 90 0x618484638163645361434382843242818431432154ba42638163645343b2b43242818431432142966194816364534253432154ba429661946453b532b4324231431054ba4296b2636453b372b532b43242514031431054ba4296b263b372b532b4324031648043104296b26384534253b37240316480431054964296b2638453b372403164804310b263b372403191839563b263516384539582b372936265325132438192867283b26351635382b37286328132
private theorem box12112_28_gram389_checked : box12112_28_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram389_run (by decide +kernel)

private def box12112_28_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram388_right.bind (run row12112Orientation.signs 32 0x6184648384636453864343b284314231431054bab3874296b563b26343b2b832b43264814281843140314310b387b263b83242314031b3874296b873b863b26343816480b3874285b873845365825382b83286328132))).map Grid.toRows)
private def box12112_28_gram390_run0 : Option (Grid 12) := box12112_28_gram390_run0Rows.map Grid.ofRows
private theorem box12112_28_gram390_run0_eq : (box12112_28_gram388_right.bind (run row12112Orientation.signs 32 0x6184648384636453864343b284314231431054bab3874296b563b26343b2b832b43264814281843140314310b387b263b83242314031b3874296b873b863b26343816480b3874285b873845365825382b83286328132)) = box12112_28_gram390_run0 := by decide +kernel

private def box12112_28_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram390_run0.bind (run row12112Orientation.signs 11 0x6184648384636453864343b284314231431054bab387))).map Grid.toRows)
private def box12112_28_gram390_run32 : Option (Grid 12) := box12112_28_gram390_run32Rows.map Grid.ofRows
private theorem box12112_28_gram390_run32_eq : (box12112_28_gram390_run0.bind (run row12112Orientation.signs 11 0x6184648384636453864343b284314231431054bab387)) = box12112_28_gram390_run32 := by decide +kernel

private theorem box12112_28_gram390_run : box12112_28_gram388_right.bind (run row12112Orientation.signs 43 0x6184648384636453864343b284314231431054bab3874296b563b26343b2b832b43264814281843140314310b387b263b83242314031b3874296b873b863b26343816480b3874285b873845365825382b83286328132) = box12112_28_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6184648384636453864343b284314231431054bab3874296b563b26343b2b832b43264814281843140314310b387b263b83242314031b3874296b873b863b26343816480b3874285b873845365825382b83286328132 box12112_28_gram390_run0_eq (box12112_28_gram390_run32_eq)

def box12112_28_gram390 : Tree 12 := .close 43 0x6184648384636453864343b284314231431054bab3874296b563b26343b2b832b43264814281843140314310b387b263b83242314031b3874296b873b863b26343816480b3874285b873845365825382b83286328132
private theorem box12112_28_gram390_checked : box12112_28_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram390_run (by decide +kernel)

def box12112_28_gram388 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b3724310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031 2 8 (-107688636678230) box12112_28_gram389 box12112_28_gram390
private theorem box12112_28_gram388_checked : box12112_28_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram388_run box12112_28_gram388_left_eq box12112_28_gram388_right_eq box12112_28_gram389_checked box12112_28_gram390_checked

def box12112_28_gram384 : Tree 12 := .split 8 0x43818132728381635162863261322130 3 6 (-61377045850388) box12112_28_gram385 box12112_28_gram388
private theorem box12112_28_gram384_checked : box12112_28_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram384_run box12112_28_gram384_left_eq box12112_28_gram384_right_eq box12112_28_gram385_checked box12112_28_gram388_checked

private def box12112_28_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram383_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130))).map Grid.toRows)
private def box12112_28_gram391_run0 : Option (Grid 12) := box12112_28_gram391_run0Rows.map Grid.ofRows
private theorem box12112_28_gram391_run0_eq : (box12112_28_gram383_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130)) = box12112_28_gram391_run0 := by decide +kernel

private theorem box12112_28_gram391_run : box12112_28_gram383_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130) = box12112_28_gram391_run0 :=
  box12112_28_gram391_run0_eq

private def box12112_28_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram391_run0 0 0 3 6 (-61377045850388) false).map Grid.toRows)
private def box12112_28_gram391_left : Option (Grid 12) := box12112_28_gram391_leftRows.map Grid.ofRows
private theorem box12112_28_gram391_left_eq : splitChild? row12112Orientation.signs box12112_28_gram391_run0 0 0 3 6 (-61377045850388) false = box12112_28_gram391_left := by decide +kernel

private def box12112_28_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram391_run0 0 0 3 6 (-61377045850388) true).map Grid.toRows)
private def box12112_28_gram391_right : Option (Grid 12) := box12112_28_gram391_rightRows.map Grid.ofRows
private theorem box12112_28_gram391_right_eq : splitChild? row12112Orientation.signs box12112_28_gram391_run0 0 0 3 6 (-61377045850388) true = box12112_28_gram391_right := by decide +kernel

private def box12112_28_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram391_left.bind (run row12112Orientation.signs 4 0x9362928686326532))).map Grid.toRows)
private def box12112_28_gram392_run0 : Option (Grid 12) := box12112_28_gram392_run0Rows.map Grid.ofRows
private theorem box12112_28_gram392_run0_eq : (box12112_28_gram391_left.bind (run row12112Orientation.signs 4 0x9362928686326532)) = box12112_28_gram392_run0 := by decide +kernel

private theorem box12112_28_gram392_run : box12112_28_gram391_left.bind (run row12112Orientation.signs 4 0x9362928686326532) = box12112_28_gram392_run0 :=
  box12112_28_gram392_run0_eq

private def box12112_28_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram392_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram392_left : Option (Grid 12) := box12112_28_gram392_leftRows.map Grid.ofRows
private theorem box12112_28_gram392_left_eq : splitChild? row12112Orientation.signs box12112_28_gram392_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram392_left := by decide +kernel

private def box12112_28_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram392_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram392_right : Option (Grid 12) := box12112_28_gram392_rightRows.map Grid.ofRows
private theorem box12112_28_gram392_right_eq : splitChild? row12112Orientation.signs box12112_28_gram392_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram392_right := by decide +kernel

private def box12112_28_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram392_left.bind (run row12112Orientation.signs 14 0x65939563958295629362927172969286768392837283538291828632))).map Grid.toRows)
private def box12112_28_gram393_run0 : Option (Grid 12) := box12112_28_gram393_run0Rows.map Grid.ofRows
private theorem box12112_28_gram393_run0_eq : (box12112_28_gram392_left.bind (run row12112Orientation.signs 14 0x65939563958295629362927172969286768392837283538291828632)) = box12112_28_gram393_run0 := by decide +kernel

private theorem box12112_28_gram393_run : box12112_28_gram392_left.bind (run row12112Orientation.signs 14 0x65939563958295629362927172969286768392837283538291828632) = box12112_28_gram393_run0 :=
  box12112_28_gram393_run0_eq

def box12112_28_gram393 : Tree 12 := .close 14 0x65939563958295629362927172969286768392837283538291828632
private theorem box12112_28_gram393_checked : box12112_28_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram393_run (by decide +kernel)

private def box12112_28_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram392_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_28_gram394_run0 : Option (Grid 12) := box12112_28_gram394_run0Rows.map Grid.ofRows
private theorem box12112_28_gram394_run0_eq : (box12112_28_gram392_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632)) = box12112_28_gram394_run0 := by decide +kernel

private theorem box12112_28_gram394_run : box12112_28_gram392_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632) = box12112_28_gram394_run0 :=
  box12112_28_gram394_run0_eq

def box12112_28_gram394 : Tree 12 := .close 10 0x9286927692857683728395639582658253828632
private theorem box12112_28_gram394_checked : box12112_28_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram394_run (by decide +kernel)

def box12112_28_gram392 : Tree 12 := .split 4 0x9362928686326532 2 8 (-107688636678230) box12112_28_gram393 box12112_28_gram394
private theorem box12112_28_gram392_checked : box12112_28_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram391_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram392_run box12112_28_gram392_left_eq box12112_28_gram392_right_eq box12112_28_gram393_checked box12112_28_gram394_checked

private def box12112_28_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram391_right.bind (run row12112Orientation.signs 5 0x80639362863265326032))).map Grid.toRows)
private def box12112_28_gram395_run0 : Option (Grid 12) := box12112_28_gram395_run0Rows.map Grid.ofRows
private theorem box12112_28_gram395_run0_eq : (box12112_28_gram391_right.bind (run row12112Orientation.signs 5 0x80639362863265326032)) = box12112_28_gram395_run0 := by decide +kernel

private theorem box12112_28_gram395_run : box12112_28_gram391_right.bind (run row12112Orientation.signs 5 0x80639362863265326032) = box12112_28_gram395_run0 :=
  box12112_28_gram395_run0_eq

private def box12112_28_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram395_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram395_left : Option (Grid 12) := box12112_28_gram395_leftRows.map Grid.ofRows
private theorem box12112_28_gram395_left_eq : splitChild? row12112Orientation.signs box12112_28_gram395_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram395_left := by decide +kernel

private def box12112_28_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram395_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram395_right : Option (Grid 12) := box12112_28_gram395_rightRows.map Grid.ofRows
private theorem box12112_28_gram395_right_eq : splitChild? row12112Orientation.signs box12112_28_gram395_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram395_right := by decide +kernel

private def box12112_28_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram395_left.bind (run row12112Orientation.signs 12 0x829692859563958292639365958292869283658253828632))).map Grid.toRows)
private def box12112_28_gram396_run0 : Option (Grid 12) := box12112_28_gram396_run0Rows.map Grid.ofRows
private theorem box12112_28_gram396_run0_eq : (box12112_28_gram395_left.bind (run row12112Orientation.signs 12 0x829692859563958292639365958292869283658253828632)) = box12112_28_gram396_run0 := by decide +kernel

private theorem box12112_28_gram396_run : box12112_28_gram395_left.bind (run row12112Orientation.signs 12 0x829692859563958292639365958292869283658253828632) = box12112_28_gram396_run0 :=
  box12112_28_gram396_run0_eq

def box12112_28_gram396 : Tree 12 := .close 12 0x829692859563958292639365958292869283658253828632
private theorem box12112_28_gram396_checked : box12112_28_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram396_run (by decide +kernel)

private def box12112_28_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram395_right.bind (run row12112Orientation.signs 29 0x86428432428184314321429642516480403143105496845340314310539895639582403192639362438192869283658253825182863281328032))).map Grid.toRows)
private def box12112_28_gram397_run0 : Option (Grid 12) := box12112_28_gram397_run0Rows.map Grid.ofRows
private theorem box12112_28_gram397_run0_eq : (box12112_28_gram395_right.bind (run row12112Orientation.signs 29 0x86428432428184314321429642516480403143105496845340314310539895639582403192639362438192869283658253825182863281328032)) = box12112_28_gram397_run0 := by decide +kernel

private theorem box12112_28_gram397_run : box12112_28_gram395_right.bind (run row12112Orientation.signs 29 0x86428432428184314321429642516480403143105496845340314310539895639582403192639362438192869283658253825182863281328032) = box12112_28_gram397_run0 :=
  box12112_28_gram397_run0_eq

def box12112_28_gram397 : Tree 12 := .close 29 0x86428432428184314321429642516480403143105496845340314310539895639582403192639362438192869283658253825182863281328032
private theorem box12112_28_gram397_checked : box12112_28_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram397_run (by decide +kernel)

def box12112_28_gram395 : Tree 12 := .split 5 0x80639362863265326032 2 8 (-107688636678230) box12112_28_gram396 box12112_28_gram397
private theorem box12112_28_gram395_checked : box12112_28_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram395_run box12112_28_gram395_left_eq box12112_28_gram395_right_eq box12112_28_gram396_checked box12112_28_gram397_checked

def box12112_28_gram391 : Tree 12 := .split 10 0x9271918281328152713251327283516261322130 3 6 (-61377045850388) box12112_28_gram392 box12112_28_gram395
private theorem box12112_28_gram391_checked : box12112_28_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram391_run box12112_28_gram391_left_eq box12112_28_gram391_right_eq box12112_28_gram392_checked box12112_28_gram395_checked

def box12112_28_gram383 : Tree 12 := .split 0 0x0 2 3 (44589032599919) box12112_28_gram384 box12112_28_gram391
private theorem box12112_28_gram383_checked : box12112_28_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram383_run box12112_28_gram383_left_eq box12112_28_gram383_right_eq box12112_28_gram384_checked box12112_28_gram391_checked

private def box12112_28_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram382_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_28_gram398_run0 : Option (Grid 12) := box12112_28_gram398_run0Rows.map Grid.ofRows
private theorem box12112_28_gram398_run0_eq : (box12112_28_gram382_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_28_gram398_run0 := by decide +kernel

private theorem box12112_28_gram398_run : box12112_28_gram382_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_28_gram398_run0 :=
  box12112_28_gram398_run0_eq

private def box12112_28_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram398_run0 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram398_left : Option (Grid 12) := box12112_28_gram398_leftRows.map Grid.ofRows
private theorem box12112_28_gram398_left_eq : splitChild? row12112Orientation.signs box12112_28_gram398_run0 0 0 2 3 (44589032599919) false = box12112_28_gram398_left := by decide +kernel

private def box12112_28_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram398_run0 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram398_right : Option (Grid 12) := box12112_28_gram398_rightRows.map Grid.ofRows
private theorem box12112_28_gram398_right_eq : splitChild? row12112Orientation.signs box12112_28_gram398_run0 0 0 2 3 (44589032599919) true = box12112_28_gram398_right := by decide +kernel

private def box12112_28_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram398_left.bind (run row12112Orientation.signs 24 0x816464838643438284324281843143104231403143104210403143106132438140312180813243818163863261322130))).map Grid.toRows)
private def box12112_28_gram399_run0 : Option (Grid 12) := box12112_28_gram399_run0Rows.map Grid.ofRows
private theorem box12112_28_gram399_run0_eq : (box12112_28_gram398_left.bind (run row12112Orientation.signs 24 0x816464838643438284324281843143104231403143104210403143106132438140312180813243818163863261322130)) = box12112_28_gram399_run0 := by decide +kernel

private theorem box12112_28_gram399_run : box12112_28_gram398_left.bind (run row12112Orientation.signs 24 0x816464838643438284324281843143104231403143104210403143106132438140312180813243818163863261322130) = box12112_28_gram399_run0 :=
  box12112_28_gram399_run0_eq

def box12112_28_gram399 : Tree 12 := .close 24 0x816464838643438284324281843143104231403143104210403143106132438140312180813243818163863261322130
private theorem box12112_28_gram399_checked : box12112_28_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram399_run (by decide +kernel)

private def box12112_28_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_28_gram400_run0 : Option (Grid 12) := box12112_28_gram400_run0Rows.map Grid.ofRows
private theorem box12112_28_gram400_run0_eq : (box12112_28_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_28_gram400_run0 := by decide +kernel

private theorem box12112_28_gram400_run : box12112_28_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_28_gram400_run0 :=
  box12112_28_gram400_run0_eq

def box12112_28_gram400 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_28_gram400_checked : box12112_28_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram400_run (by decide +kernel)

def box12112_28_gram398 : Tree 12 := .split 3 0x863242858652 2 3 (44589032599919) box12112_28_gram399 box12112_28_gram400
private theorem box12112_28_gram398_checked : box12112_28_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram398_run box12112_28_gram398_left_eq box12112_28_gram398_right_eq box12112_28_gram399_checked box12112_28_gram400_checked

def box12112_28_gram382 : Tree 12 := .split 4 0x6130867365326032 2 8 (-96415740332584) box12112_28_gram383 box12112_28_gram398
theorem box12112_28_gram382_checked : box12112_28_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram382_run box12112_28_gram382_left_eq box12112_28_gram382_right_eq box12112_28_gram383_checked box12112_28_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
