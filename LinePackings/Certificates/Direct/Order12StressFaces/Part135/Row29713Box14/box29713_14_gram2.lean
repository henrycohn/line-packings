module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

/-! # Gram checks for row 29713 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275))).map Grid.toRows)
private def box29713_14_gram2_run0 : Option (Grid 12) := box29713_14_gram2_run0Rows.map Grid.ofRows
private theorem box29713_14_gram2_run0_eq : (box29713_14_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275)) = box29713_14_gram2_run0 := by decide +kernel

private theorem box29713_14_gram2_run : box29713_14_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275) = box29713_14_gram2_run0 :=
  box29713_14_gram2_run0_eq

private def box29713_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram2_run0 0 0 1 10 (74288966524605) false).map Grid.toRows)
private def box29713_14_gram2_left : Option (Grid 12) := box29713_14_gram2_leftRows.map Grid.ofRows
private theorem box29713_14_gram2_left_eq : splitChild? row29713Orientation.signs box29713_14_gram2_run0 0 0 1 10 (74288966524605) false = box29713_14_gram2_left := by decide +kernel

private def box29713_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram2_run0 0 0 1 10 (74288966524605) true).map Grid.toRows)
private def box29713_14_gram2_right : Option (Grid 12) := box29713_14_gram2_rightRows.map Grid.ofRows
private theorem box29713_14_gram2_right_eq : splitChild? row29713Orientation.signs box29713_14_gram2_run0 0 0 1 10 (74288966524605) true = box29713_14_gram2_right := by decide +kernel

private def box29713_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram2_left.bind (run row29713Orientation.signs 11 0xa541a931a19387a1a891a93171a091a3a193a9b190a1))).map Grid.toRows)
private def box29713_14_gram3_run0 : Option (Grid 12) := box29713_14_gram3_run0Rows.map Grid.ofRows
private theorem box29713_14_gram3_run0_eq : (box29713_14_gram2_left.bind (run row29713Orientation.signs 11 0xa541a931a19387a1a891a93171a091a3a193a9b190a1)) = box29713_14_gram3_run0 := by decide +kernel

private theorem box29713_14_gram3_run : box29713_14_gram2_left.bind (run row29713Orientation.signs 11 0xa541a931a19387a1a891a93171a091a3a193a9b190a1) = box29713_14_gram3_run0 :=
  box29713_14_gram3_run0_eq

private def box29713_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram3_run0 0 0 5 10 (-114966034079700) false).map Grid.toRows)
private def box29713_14_gram3_left : Option (Grid 12) := box29713_14_gram3_leftRows.map Grid.ofRows
private theorem box29713_14_gram3_left_eq : splitChild? row29713Orientation.signs box29713_14_gram3_run0 0 0 5 10 (-114966034079700) false = box29713_14_gram3_left := by decide +kernel

private def box29713_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram3_run0 0 0 5 10 (-114966034079700) true).map Grid.toRows)
private def box29713_14_gram3_right : Option (Grid 12) := box29713_14_gram3_rightRows.map Grid.ofRows
private theorem box29713_14_gram3_right_eq : splitChild? row29713Orientation.signs box29713_14_gram3_run0 0 0 5 10 (-114966034079700) true = box29713_14_gram3_right := by decide +kernel

private def box29713_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram3_left.bind (run row29713Orientation.signs 27 0x219592858594958494636352853283a1a89192819451534196ba95ba32a721a752a6b6a573a543a571a5a275a26581a4a87443a1a451))).map Grid.toRows)
private def box29713_14_gram4_run0 : Option (Grid 12) := box29713_14_gram4_run0Rows.map Grid.ofRows
private theorem box29713_14_gram4_run0_eq : (box29713_14_gram3_left.bind (run row29713Orientation.signs 27 0x219592858594958494636352853283a1a89192819451534196ba95ba32a721a752a6b6a573a543a571a5a275a26581a4a87443a1a451)) = box29713_14_gram4_run0 := by decide +kernel

private theorem box29713_14_gram4_run : box29713_14_gram3_left.bind (run row29713Orientation.signs 27 0x219592858594958494636352853283a1a89192819451534196ba95ba32a721a752a6b6a573a543a571a5a275a26581a4a87443a1a451) = box29713_14_gram4_run0 :=
  box29713_14_gram4_run0_eq

def box29713_14_gram4 : Tree 12 := .close 27 0x219592858594958494636352853283a1a89192819451534196ba95ba32a721a752a6b6a573a543a571a5a275a26581a4a87443a1a451
private theorem box29713_14_gram4_checked : box29713_14_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram4_run (by decide +kernel)

private def box29713_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram3_right.bind (run row29713Orientation.signs 32 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a481a491a3a1936193a0937082a9b187a195a143a1b0a180a150a140a1a891b091a4519451a931903171a096ba95ba63bab3a9b1a591a3a193a093a9b1b6a5b1a5))).map Grid.toRows)
private def box29713_14_gram5_run0 : Option (Grid 12) := box29713_14_gram5_run0Rows.map Grid.ofRows
private theorem box29713_14_gram5_run0_eq : (box29713_14_gram3_right.bind (run row29713Orientation.signs 32 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a481a491a3a1936193a0937082a9b187a195a143a1b0a180a150a140a1a891b091a4519451a931903171a096ba95ba63bab3a9b1a591a3a193a093a9b1b6a5b1a5)) = box29713_14_gram5_run0 := by decide +kernel

private def box29713_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram5_run0.bind (run row29713Orientation.signs 32 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a4))).map Grid.toRows)
private def box29713_14_gram5_run32 : Option (Grid 12) := box29713_14_gram5_run32Rows.map Grid.ofRows
private theorem box29713_14_gram5_run32_eq : (box29713_14_gram5_run0.bind (run row29713Orientation.signs 32 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a4)) = box29713_14_gram5_run32 := by decide +kernel

private def box29713_14_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram5_run32.bind (run row29713Orientation.signs 7 0x642060bab0a94298a9b564959485))).map Grid.toRows)
private def box29713_14_gram5_run64 : Option (Grid 12) := box29713_14_gram5_run64Rows.map Grid.ofRows
private theorem box29713_14_gram5_run64_eq : (box29713_14_gram5_run32.bind (run row29713Orientation.signs 7 0x642060bab0a94298a9b564959485)) = box29713_14_gram5_run64 := by decide +kernel

private theorem box29713_14_gram5_run : box29713_14_gram3_right.bind (run row29713Orientation.signs 71 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a481a491a3a1936193a0937082a9b187a195a143a1b0a180a150a140a1a891b091a4519451a931903171a096ba95ba63bab3a9b1a591a3a193a093a9b1b6a5b1a5) = box29713_14_gram5_run64 :=
  run_from_eq row29713Orientation.signs 32 39 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a481a491a3a1936193a0937082a9b187a195a143a1b0a180a150a140a1a891b091a4519451a931903171a096ba95ba63bab3a9b1a591a3a193a093a9b1b6a5b1a5 box29713_14_gram5_run0_eq (run_from_eq row29713Orientation.signs 32 7 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a4 box29713_14_gram5_run32_eq (box29713_14_gram5_run64_eq))

def box29713_14_gram5 : Tree 12 := .close 71 0x642060bab0a94298a9b564959485859496849584a09392839263645386328532a9b153a143a1b0a140a14391968194515341a9319031a470325096ba95ba63ba50bab3a9b0a983969486b1a596a481a491a3a1936193a0937082a9b187a195a143a1b0a180a150a140a1a891b091a4519451a931903171a096ba95ba63bab3a9b1a591a3a193a093a9b1b6a5b1a5
private theorem box29713_14_gram5_checked : box29713_14_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram5_run (by decide +kernel)

def box29713_14_gram3 : Tree 12 := .split 11 0xa541a931a19387a1a891a93171a091a3a193a9b190a1 5 10 (-114966034079700) box29713_14_gram4 box29713_14_gram5
private theorem box29713_14_gram3_checked : box29713_14_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram3_run box29713_14_gram3_left_eq box29713_14_gram3_right_eq box29713_14_gram4_checked box29713_14_gram5_checked

private def box29713_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram2_right.bind (run row29713Orientation.signs 1 0x71a5))).map Grid.toRows)
private def box29713_14_gram6_run0 : Option (Grid 12) := box29713_14_gram6_run0Rows.map Grid.ofRows
private theorem box29713_14_gram6_run0_eq : (box29713_14_gram2_right.bind (run row29713Orientation.signs 1 0x71a5)) = box29713_14_gram6_run0 := by decide +kernel

private theorem box29713_14_gram6_run : box29713_14_gram2_right.bind (run row29713Orientation.signs 1 0x71a5) = box29713_14_gram6_run0 :=
  box29713_14_gram6_run0_eq

private def box29713_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram6_run0 0 0 1 10 (95074690371571) false).map Grid.toRows)
private def box29713_14_gram6_left : Option (Grid 12) := box29713_14_gram6_leftRows.map Grid.ofRows
private theorem box29713_14_gram6_left_eq : splitChild? row29713Orientation.signs box29713_14_gram6_run0 0 0 1 10 (95074690371571) false = box29713_14_gram6_left := by decide +kernel

private def box29713_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram6_run0 0 0 1 10 (95074690371571) true).map Grid.toRows)
private def box29713_14_gram6_right : Option (Grid 12) := box29713_14_gram6_rightRows.map Grid.ofRows
private theorem box29713_14_gram6_right_eq : splitChild? row29713Orientation.signs box29713_14_gram6_run0 0 0 1 10 (95074690371571) true = box29713_14_gram6_right := by decide +kernel

private def box29713_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram6_left.bind (run row29713Orientation.signs 9 0x87a1a87487a1a87471a0a9b1a451a541a031))).map Grid.toRows)
private def box29713_14_gram7_run0 : Option (Grid 12) := box29713_14_gram7_run0Rows.map Grid.ofRows
private theorem box29713_14_gram7_run0_eq : (box29713_14_gram6_left.bind (run row29713Orientation.signs 9 0x87a1a87487a1a87471a0a9b1a451a541a031)) = box29713_14_gram7_run0 := by decide +kernel

private theorem box29713_14_gram7_run : box29713_14_gram6_left.bind (run row29713Orientation.signs 9 0x87a1a87487a1a87471a0a9b1a451a541a031) = box29713_14_gram7_run0 :=
  box29713_14_gram7_run0_eq

private def box29713_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram7_run0 0 0 5 10 (-108039587741321) false).map Grid.toRows)
private def box29713_14_gram7_left : Option (Grid 12) := box29713_14_gram7_leftRows.map Grid.ofRows
private theorem box29713_14_gram7_left_eq : splitChild? row29713Orientation.signs box29713_14_gram7_run0 0 0 5 10 (-108039587741321) false = box29713_14_gram7_left := by decide +kernel

private def box29713_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram7_run0 0 0 5 10 (-108039587741321) true).map Grid.toRows)
private def box29713_14_gram7_right : Option (Grid 12) := box29713_14_gram7_rightRows.map Grid.ofRows
private theorem box29713_14_gram7_right_eq : splitChild? row29713Orientation.signs box29713_14_gram7_run0 0 0 5 10 (-108039587741321) true = box29713_14_gram7_right := by decide +kernel

private def box29713_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram7_left.bind (run row29713Orientation.signs 32 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5b365a2658174a95386727652763287a1b891b861b461534175a071a042a752a676b5b6a5b4a573a543a532a571a561a570a5a27581a461a4a87443a150a1a451))).map Grid.toRows)
private def box29713_14_gram8_run0 : Option (Grid 12) := box29713_14_gram8_run0Rows.map Grid.ofRows
private theorem box29713_14_gram8_run0_eq : (box29713_14_gram7_left.bind (run row29713Orientation.signs 32 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5b365a2658174a95386727652763287a1b891b861b461534175a071a042a752a676b5b6a5b4a573a543a532a571a561a570a5a27581a461a4a87443a150a1a451)) = box29713_14_gram8_run0 := by decide +kernel

private def box29713_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram8_run0.bind (run row29713Orientation.signs 27 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5))).map Grid.toRows)
private def box29713_14_gram8_run32 : Option (Grid 12) := box29713_14_gram8_run32Rows.map Grid.ofRows
private theorem box29713_14_gram8_run32_eq : (box29713_14_gram8_run0.bind (run row29713Orientation.signs 27 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5)) = box29713_14_gram8_run32 := by decide +kernel

private theorem box29713_14_gram8_run : box29713_14_gram7_left.bind (run row29713Orientation.signs 59 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5b365a2658174a95386727652763287a1b891b861b461534175a071a042a752a676b5b6a5b4a573a543a532a571a561a570a5a27581a461a4a87443a150a1a451) = box29713_14_gram8_run32 :=
  run_from_eq row29713Orientation.signs 32 27 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5b365a2658174a95386727652763287a1b891b861b461534175a071a042a752a676b5b6a5b4a573a543a532a571a561a570a5a27581a461a4a87443a150a1a451 box29713_14_gram8_run0_eq (box29713_14_gram8_run32_eq)

def box29713_14_gram8 : Tree 12 := .close 59 0x819696b595848174946387b295b286728742853292b1b8919681b2819281425196ba95ba63ba83b942b832a721a7b2a664b5b7a5b3a5b365a2658174a95386727652763287a1b891b861b461534175a071a042a752a676b5b6a5b4a573a543a532a571a561a570a5a27581a461a4a87443a150a1a451
private theorem box29713_14_gram8_checked : box29713_14_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram8_run (by decide +kernel)

private def box29713_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram7_right.bind (run row29713Orientation.signs 2 0xb6a576a5))).map Grid.toRows)
private def box29713_14_gram9_run0 : Option (Grid 12) := box29713_14_gram9_run0Rows.map Grid.ofRows
private theorem box29713_14_gram9_run0_eq : (box29713_14_gram7_right.bind (run row29713Orientation.signs 2 0xb6a576a5)) = box29713_14_gram9_run0 := by decide +kernel

private theorem box29713_14_gram9_run : box29713_14_gram7_right.bind (run row29713Orientation.signs 2 0xb6a576a5) = box29713_14_gram9_run0 :=
  box29713_14_gram9_run0_eq

private def box29713_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram9_run0 0 0 1 10 (84681828448088) false).map Grid.toRows)
private def box29713_14_gram9_left : Option (Grid 12) := box29713_14_gram9_leftRows.map Grid.ofRows
private theorem box29713_14_gram9_left_eq : splitChild? row29713Orientation.signs box29713_14_gram9_run0 0 0 1 10 (84681828448088) false = box29713_14_gram9_left := by decide +kernel

private def box29713_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram9_run0 0 0 1 10 (84681828448088) true).map Grid.toRows)
private def box29713_14_gram9_right : Option (Grid 12) := box29713_14_gram9_rightRows.map Grid.ofRows
private theorem box29713_14_gram9_right_eq : splitChild? row29713Orientation.signs box29713_14_gram9_run0 0 0 1 10 (84681828448088) true = box29713_14_gram9_right := by decide +kernel

private def box29713_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram9_left.bind (run row29713Orientation.signs 24 0x5491945195ba948664b5867287a1a891a931b4a0a47096ba91a37062a9b1a93176a060bab1a5b0a5b0a150a140a1a031))).map Grid.toRows)
private def box29713_14_gram10_run0 : Option (Grid 12) := box29713_14_gram10_run0Rows.map Grid.ofRows
private theorem box29713_14_gram10_run0_eq : (box29713_14_gram9_left.bind (run row29713Orientation.signs 24 0x5491945195ba948664b5867287a1a891a931b4a0a47096ba91a37062a9b1a93176a060bab1a5b0a5b0a150a140a1a031)) = box29713_14_gram10_run0 := by decide +kernel

private theorem box29713_14_gram10_run : box29713_14_gram9_left.bind (run row29713Orientation.signs 24 0x5491945195ba948664b5867287a1a891a931b4a0a47096ba91a37062a9b1a93176a060bab1a5b0a5b0a150a140a1a031) = box29713_14_gram10_run0 :=
  box29713_14_gram10_run0_eq

def box29713_14_gram10 : Tree 12 := .close 24 0x5491945195ba948664b5867287a1a891a931b4a0a47096ba91a37062a9b1a93176a060bab1a5b0a5b0a150a140a1a031
private theorem box29713_14_gram10_checked : box29713_14_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram10_run (by decide +kernel)

private def box29713_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram9_right.bind (run row29713Orientation.signs 32 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b576a5b3a5b0a58174b864a8648672706287a15341504176a075a0b4a0b3a071a096ba60ba64b5b4a571a561a5b0a5a874b4a143a1b0a150a140a1a451a931a031))).map Grid.toRows)
private def box29713_14_gram11_run0 : Option (Grid 12) := box29713_14_gram11_run0Rows.map Grid.ofRows
private theorem box29713_14_gram11_run0_eq : (box29713_14_gram9_right.bind (run row29713Orientation.signs 32 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b576a5b3a5b0a58174b864a8648672706287a15341504176a075a0b4a0b3a071a096ba60ba64b5b4a571a561a5b0a5a874b4a143a1b0a150a140a1a451a931a031)) = box29713_14_gram11_run0 := by decide +kernel

private def box29713_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram11_run0.bind (run row29713Orientation.signs 32 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b5))).map Grid.toRows)
private def box29713_14_gram11_run32 : Option (Grid 12) := box29713_14_gram11_run32Rows.map Grid.ofRows
private theorem box29713_14_gram11_run32_eq : (box29713_14_gram11_run0.bind (run row29713Orientation.signs 32 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b5)) = box29713_14_gram11_run32 := by decide +kernel

private def box29713_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram11_run32.bind (run row29713Orientation.signs 18 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a4707640))).map Grid.toRows)
private def box29713_14_gram11_run64 : Option (Grid 12) := box29713_14_gram11_run64Rows.map Grid.ofRows
private theorem box29713_14_gram11_run64_eq : (box29713_14_gram11_run32.bind (run row29713Orientation.signs 18 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a4707640)) = box29713_14_gram11_run64 := by decide +kernel

private theorem box29713_14_gram11_run : box29713_14_gram9_right.bind (run row29713Orientation.signs 82 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b576a5b3a5b0a58174b864a8648672706287a15341504176a075a0b4a0b3a071a096ba60ba64b5b4a571a561a5b0a5a874b4a143a1b0a150a140a1a451a931a031) = box29713_14_gram11_run64 :=
  run_from_eq row29713Orientation.signs 32 50 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b576a5b3a5b0a58174b864a8648672706287a15341504176a075a0b4a0b3a071a096ba60ba64b5b4a571a561a5b0a5a874b4a143a1b0a150a140a1a451a931a031 box29713_14_gram11_run0_eq (run_from_eq row29713Orientation.signs 32 18 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b5 box29713_14_gram11_run32_eq (box29713_14_gram11_run64_eq))

def box29713_14_gram11 : Tree 12 := .close 82 0xb496b486948686b564b5b86596b49684856394638543867296b143a1b891b4a0a470764063ba83b9b3988396948664b596b481a461a49684b864a8648364b15485639463a8438672706287b143a1b8919681b7a0b4a0a470764063ba60ba83b9948664b576a5b3a5b0a58174b864a8648672706287a15341504176a075a0b4a0b3a071a096ba60ba64b5b4a571a561a5b0a5a874b4a143a1b0a150a140a1a451a931a031
private theorem box29713_14_gram11_checked : box29713_14_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram11_run (by decide +kernel)

def box29713_14_gram9 : Tree 12 := .split 2 0xb6a576a5 1 10 (84681828448088) box29713_14_gram10 box29713_14_gram11
private theorem box29713_14_gram9_checked : box29713_14_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram9_run box29713_14_gram9_left_eq box29713_14_gram9_right_eq box29713_14_gram10_checked box29713_14_gram11_checked

def box29713_14_gram7 : Tree 12 := .split 9 0x87a1a87487a1a87471a0a9b1a451a541a031 5 10 (-108039587741321) box29713_14_gram8 box29713_14_gram9
private theorem box29713_14_gram7_checked : box29713_14_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram7_run box29713_14_gram7_left_eq box29713_14_gram7_right_eq box29713_14_gram8_checked box29713_14_gram9_checked

private def box29713_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram6_right.bind (run row29713Orientation.signs 32 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4a8748174b354b15494638672706296b1b861b4614051872176a075a071a0531096ba60bab6a576a5b4a564a571a561a5b0a5a9b143a1b0a150a1a451a541a031))).map Grid.toRows)
private def box29713_14_gram12_run0 : Option (Grid 12) := box29713_14_gram12_run0Rows.map Grid.ofRows
private theorem box29713_14_gram12_run0_eq : (box29713_14_gram6_right.bind (run row29713Orientation.signs 32 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4a8748174b354b15494638672706296b1b861b4614051872176a075a071a0531096ba60bab6a576a5b4a564a571a561a5b0a5a9b143a1b0a150a1a451a541a031)) = box29713_14_gram12_run0 := by decide +kernel

private def box29713_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram12_run0.bind (run row29713Orientation.signs 24 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4))).map Grid.toRows)
private def box29713_14_gram12_run32 : Option (Grid 12) := box29713_14_gram12_run32Rows.map Grid.ofRows
private theorem box29713_14_gram12_run32_eq : (box29713_14_gram12_run0.bind (run row29713Orientation.signs 24 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4)) = box29713_14_gram12_run32 := by decide +kernel

private theorem box29713_14_gram12_run : box29713_14_gram6_right.bind (run row29713Orientation.signs 56 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4a8748174b354b15494638672706296b1b861b4614051872176a075a071a0531096ba60bab6a576a5b4a564a571a561a5b0a5a9b143a1b0a150a1a451a541a031) = box29713_14_gram12_run32 :=
  run_from_eq row29713Orientation.signs 32 24 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4a8748174b354b15494638672706296b1b861b4614051872176a075a071a0531096ba60bab6a576a5b4a564a571a561a5b0a5a9b143a1b0a150a1a451a541a031 box29713_14_gram12_run0_eq (box29713_14_gram12_run32_eq)

def box29713_14_gram12 : Tree 12 := .close 56 0xb196b18696b496848174b69361839463867296b186b187a1b8919681a831b4a071a063ba83b9948664b576a5b3a561a4a8748174b354b15494638672706296b1b861b4614051872176a075a071a0531096ba60bab6a576a5b4a564a571a561a5b0a5a9b143a1b0a150a1a451a541a031
private theorem box29713_14_gram12_checked : box29713_14_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram12_run (by decide +kernel)

def box29713_14_gram6 : Tree 12 := .split 1 0x71a5 1 10 (95074690371571) box29713_14_gram7 box29713_14_gram12
private theorem box29713_14_gram6_checked : box29713_14_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram6_run box29713_14_gram6_left_eq box29713_14_gram6_right_eq box29713_14_gram7_checked box29713_14_gram12_checked

def box29713_14_gram2 : Tree 12 := .split 3 0x50a752a6a275 1 10 (74288966524605) box29713_14_gram3 box29713_14_gram6
theorem box29713_14_gram2_checked : box29713_14_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram2_run box29713_14_gram2_left_eq box29713_14_gram2_right_eq box29713_14_gram3_checked box29713_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
