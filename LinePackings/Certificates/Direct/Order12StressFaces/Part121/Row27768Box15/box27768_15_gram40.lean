module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram26_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210))).map Grid.toRows)
private def box27768_15_gram40_run0 : Option (Grid 12) := box27768_15_gram40_run0Rows.map Grid.ofRows
private theorem box27768_15_gram40_run0_eq : (box27768_15_gram26_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210)) = box27768_15_gram40_run0 := by decide +kernel

private theorem box27768_15_gram40_run : box27768_15_gram26_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210) = box27768_15_gram40_run0 :=
  box27768_15_gram40_run0_eq

private def box27768_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram40_run0 0 0 1 2 (77413779066878) false).map Grid.toRows)
private def box27768_15_gram40_left : Option (Grid 12) := box27768_15_gram40_leftRows.map Grid.ofRows
private theorem box27768_15_gram40_left_eq : splitChild? row27768Orientation.signs box27768_15_gram40_run0 0 0 1 2 (77413779066878) false = box27768_15_gram40_left := by decide +kernel

private def box27768_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram40_run0 0 0 1 2 (77413779066878) true).map Grid.toRows)
private def box27768_15_gram40_right : Option (Grid 12) := box27768_15_gram40_rightRows.map Grid.ofRows
private theorem box27768_15_gram40_right_eq : splitChild? row27768Orientation.signs box27768_15_gram40_run0 0 0 1 2 (77413779066878) true = box27768_15_gram40_right := by decide +kernel

private def box27768_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram40_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210))).map Grid.toRows)
private def box27768_15_gram41_run0 : Option (Grid 12) := box27768_15_gram41_run0Rows.map Grid.ofRows
private theorem box27768_15_gram41_run0_eq : (box27768_15_gram40_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210)) = box27768_15_gram41_run0 := by decide +kernel

private theorem box27768_15_gram41_run : box27768_15_gram40_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210) = box27768_15_gram41_run0 :=
  box27768_15_gram41_run0_eq

private def box27768_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram41_run0 0 0 0 5 (110729809733630) false).map Grid.toRows)
private def box27768_15_gram41_left : Option (Grid 12) := box27768_15_gram41_leftRows.map Grid.ofRows
private theorem box27768_15_gram41_left_eq : splitChild? row27768Orientation.signs box27768_15_gram41_run0 0 0 0 5 (110729809733630) false = box27768_15_gram41_left := by decide +kernel

private def box27768_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram41_run0 0 0 0 5 (110729809733630) true).map Grid.toRows)
private def box27768_15_gram41_right : Option (Grid 12) := box27768_15_gram41_rightRows.map Grid.ofRows
private theorem box27768_15_gram41_right_eq : splitChild? row27768Orientation.signs box27768_15_gram41_run0 0 0 0 5 (110729809733630) true = box27768_15_gram41_right := by decide +kernel

private def box27768_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram41_left.bind (run row27768Orientation.signs 23 0x9540915480a39053a32195409053a271635091509540b2647154a054905360527642753240514231435053105210))).map Grid.toRows)
private def box27768_15_gram42_run0 : Option (Grid 12) := box27768_15_gram42_run0Rows.map Grid.ofRows
private theorem box27768_15_gram42_run0_eq : (box27768_15_gram41_left.bind (run row27768Orientation.signs 23 0x9540915480a39053a32195409053a271635091509540b2647154a054905360527642753240514231435053105210)) = box27768_15_gram42_run0 := by decide +kernel

private theorem box27768_15_gram42_run : box27768_15_gram41_left.bind (run row27768Orientation.signs 23 0x9540915480a39053a32195409053a271635091509540b2647154a054905360527642753240514231435053105210) = box27768_15_gram42_run0 :=
  box27768_15_gram42_run0_eq

private def box27768_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram42_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27768_15_gram42_left : Option (Grid 12) := box27768_15_gram42_leftRows.map Grid.ofRows
private theorem box27768_15_gram42_left_eq : splitChild? row27768Orientation.signs box27768_15_gram42_run0 0 0 1 2 (69490877881332) false = box27768_15_gram42_left := by decide +kernel

private def box27768_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram42_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27768_15_gram42_right : Option (Grid 12) := box27768_15_gram42_rightRows.map Grid.ofRows
private theorem box27768_15_gram42_right_eq : splitChild? row27768Orientation.signs box27768_15_gram42_run0 0 0 1 2 (69490877881332) true = box27768_15_gram42_right := by decide +kernel

private def box27768_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram42_left.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783867392539053b792b362974298327632753287a182a1a271732195408230b264715487a380a392539053635261526052604275324251a3217321532152103210))).map Grid.toRows)
private def box27768_15_gram43_run0 : Option (Grid 12) := box27768_15_gram43_run0Rows.map Grid.ofRows
private theorem box27768_15_gram43_run0_eq : (box27768_15_gram42_left.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783867392539053b792b362974298327632753287a182a1a271732195408230b264715487a380a392539053635261526052604275324251a3217321532152103210)) = box27768_15_gram43_run0 := by decide +kernel

private def box27768_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram43_run0.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783))).map Grid.toRows)
private def box27768_15_gram43_run32 : Option (Grid 12) := box27768_15_gram43_run32Rows.map Grid.ofRows
private theorem box27768_15_gram43_run32_eq : (box27768_15_gram43_run0.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783)) = box27768_15_gram43_run32 := by decide +kernel

private def box27768_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram43_run32.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a6219540))).map Grid.toRows)
private def box27768_15_gram43_run64 : Option (Grid 12) := box27768_15_gram43_run64Rows.map Grid.ofRows
private theorem box27768_15_gram43_run64_eq : (box27768_15_gram43_run32.bind (run row27768Orientation.signs 32 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a6219540)) = box27768_15_gram43_run64 := by decide +kernel

private def box27768_15_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram43_run64.bind (run row27768Orientation.signs 3 0x52b6b2a6a6b5))).map Grid.toRows)
private def box27768_15_gram43_run96 : Option (Grid 12) := box27768_15_gram43_run96Rows.map Grid.ofRows
private theorem box27768_15_gram43_run96_eq : (box27768_15_gram43_run64.bind (run row27768Orientation.signs 3 0x52b6b2a6a6b5)) = box27768_15_gram43_run96 := by decide +kernel

private theorem box27768_15_gram43_run : box27768_15_gram42_left.bind (run row27768Orientation.signs 99 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783867392539053b792b362974298327632753287a182a1a271732195408230b264715487a380a392539053635261526052604275324251a3217321532152103210) = box27768_15_gram43_run96 :=
  run_from_eq row27768Orientation.signs 32 67 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783867392539053b792b362974298327632753287a182a1a271732195408230b264715487a380a392539053635261526052604275324251a3217321532152103210 box27768_15_gram43_run0_eq (run_from_eq row27768Orientation.signs 32 35 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783 box27768_15_gram43_run32_eq (run_from_eq row27768Orientation.signs 32 3 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a6219540 box27768_15_gram43_run64_eq (box27768_15_gram43_run96_eq)))

def box27768_15_gram43 : Tree 12 := .close 99 0x52b6b2a6a6b5ba65b265b593b562b3626352ba81b28182715321954063b9b3a882b652b6b176ba65b365b265b593b193819386739053b792b56287a1b781b2818271a621954082b6b176b3659154b593b1938193ba83867392539053b792b3629742983287a1b781b281a2718271a321732196509640954082b6b17691547154b1938193b783867392539053b792b362974298327632753287a182a1a271732195408230b264715487a380a392539053635261526052604275324251a3217321532152103210
private theorem box27768_15_gram43_checked : box27768_15_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram43_run (by decide +kernel)

private def box27768_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram42_right.bind (run row27768Orientation.signs 32 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b34298327632753287a182a1a27173216321b490965064509540b264b064715492539053b492b06263526152605260428732753282a14251732153219250823052103210))).map Grid.toRows)
private def box27768_15_gram44_run0 : Option (Grid 12) := box27768_15_gram44_run0Rows.map Grid.ofRows
private theorem box27768_15_gram44_run0_eq : (box27768_15_gram42_right.bind (run row27768Orientation.signs 32 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b34298327632753287a182a1a27173216321b490965064509540b264b064715492539053b492b06263526152605260428732753282a14251732153219250823052103210)) = box27768_15_gram44_run0 := by decide +kernel

private def box27768_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram44_run0.bind (run row27768Orientation.signs 32 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b3429832))).map Grid.toRows)
private def box27768_15_gram44_run32 : Option (Grid 12) := box27768_15_gram44_run32Rows.map Grid.ofRows
private theorem box27768_15_gram44_run32_eq : (box27768_15_gram44_run0.bind (run row27768Orientation.signs 32 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b3429832)) = box27768_15_gram44_run32 := by decide +kernel

private def box27768_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram44_run32.bind (run row27768Orientation.signs 9 0x32a882b6b26586b4b274b764b59384938673))).map Grid.toRows)
private def box27768_15_gram44_run64 : Option (Grid 12) := box27768_15_gram44_run64Rows.map Grid.ofRows
private theorem box27768_15_gram44_run64_eq : (box27768_15_gram44_run32.bind (run row27768Orientation.signs 9 0x32a882b6b26586b4b274b764b59384938673)) = box27768_15_gram44_run64 := by decide +kernel

private theorem box27768_15_gram44_run : box27768_15_gram42_right.bind (run row27768Orientation.signs 73 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b34298327632753287a182a1a27173216321b490965064509540b264b064715492539053b492b06263526152605260428732753282a14251732153219250823052103210) = box27768_15_gram44_run64 :=
  run_from_eq row27768Orientation.signs 32 41 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b34298327632753287a182a1a27173216321b490965064509540b264b064715492539053b492b06263526152605260428732753282a14251732153219250823052103210 box27768_15_gram44_run0_eq (run_from_eq row27768Orientation.signs 32 9 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b3429832 box27768_15_gram44_run32_eq (box27768_15_gram44_run64_eq))

def box27768_15_gram44 : Tree 12 := .close 73 0x32a882b6b26586b4b274b764b59384938673b36298327632843287a1b781b281a271a3217321b490954086b963b998b682b6b176b36596b4b764b0647154b593b1938193b783867382739053b362b34298327632753287a182a1a27173216321b490965064509540b264b064715492539053b492b06263526152605260428732753282a14251732153219250823052103210
private theorem box27768_15_gram44_checked : box27768_15_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram44_run (by decide +kernel)

def box27768_15_gram42 : Tree 12 := .split 23 0x9540915480a39053a32195409053a271635091509540b2647154a054905360527642753240514231435053105210 1 2 (69490877881332) box27768_15_gram43 box27768_15_gram44
private theorem box27768_15_gram42_checked : box27768_15_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram42_run box27768_15_gram42_left_eq box27768_15_gram42_right_eq box27768_15_gram43_checked box27768_15_gram44_checked

private def box27768_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram41_right.bind (run row27768Orientation.signs 11 0x905380a343509150a054a45242514051954053105210))).map Grid.toRows)
private def box27768_15_gram45_run0 : Option (Grid 12) := box27768_15_gram45_run0Rows.map Grid.ofRows
private theorem box27768_15_gram45_run0_eq : (box27768_15_gram41_right.bind (run row27768Orientation.signs 11 0x905380a343509150a054a45242514051954053105210)) = box27768_15_gram45_run0 := by decide +kernel

private theorem box27768_15_gram45_run : box27768_15_gram41_right.bind (run row27768Orientation.signs 11 0x905380a343509150a054a45242514051954053105210) = box27768_15_gram45_run0 :=
  box27768_15_gram45_run0_eq

private def box27768_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram45_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27768_15_gram45_left : Option (Grid 12) := box27768_15_gram45_leftRows.map Grid.ofRows
private theorem box27768_15_gram45_left_eq : splitChild? row27768Orientation.signs box27768_15_gram45_run0 0 0 1 2 (69490877881332) false = box27768_15_gram45_left := by decide +kernel

private def box27768_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram45_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27768_15_gram45_right : Option (Grid 12) := box27768_15_gram45_rightRows.map Grid.ofRows
private theorem box27768_15_gram45_right_eq : splitChild? row27768Orientation.signs box27768_15_gram45_run0 0 0 1 2 (69490877881332) true = box27768_15_gram45_right := by decide +kernel

private def box27768_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram45_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b4909053b492b162b062753287a182a1a271762173216321645043509540b26471549253635261526052764260428732753282a1a271425173215321823052103210))).map Grid.toRows)
private def box27768_15_gram46_run0 : Option (Grid 12) := box27768_15_gram46_run0Rows.map Grid.ofRows
private theorem box27768_15_gram46_run0_eq : (box27768_15_gram45_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b4909053b492b162b062753287a182a1a271762173216321645043509540b26471549253635261526052764260428732753282a1a271425173215321823052103210)) = box27768_15_gram46_run0 := by decide +kernel

private def box27768_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram46_run0.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b490))).map Grid.toRows)
private def box27768_15_gram46_run32 : Option (Grid 12) := box27768_15_gram46_run32Rows.map Grid.ofRows
private theorem box27768_15_gram46_run32_eq : (box27768_15_gram46_run0.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b490)) = box27768_15_gram46_run32 := by decide +kernel

private def box27768_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram46_run32.bind (run row27768Orientation.signs 6 0xb3a8ba65b36563b4b593b490))).map Grid.toRows)
private def box27768_15_gram46_run64 : Option (Grid 12) := box27768_15_gram46_run64Rows.map Grid.ofRows
private theorem box27768_15_gram46_run64_eq : (box27768_15_gram46_run32.bind (run row27768Orientation.signs 6 0xb3a8ba65b36563b4b593b490)) = box27768_15_gram46_run64 := by decide +kernel

private theorem box27768_15_gram46_run : box27768_15_gram45_left.bind (run row27768Orientation.signs 70 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b4909053b492b162b062753287a182a1a271762173216321645043509540b26471549253635261526052764260428732753282a1a271425173215321823052103210) = box27768_15_gram46_run64 :=
  run_from_eq row27768Orientation.signs 32 38 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b4909053b492b162b062753287a182a1a271762173216321645043509540b26471549253635261526052764260428732753282a1a271425173215321823052103210 box27768_15_gram46_run0_eq (run_from_eq row27768Orientation.signs 32 6 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b490 box27768_15_gram46_run32_eq (box27768_15_gram46_run64_eq))

def box27768_15_gram46 : Tree 12 := .close 70 0xb3a8ba65b36563b4b593b490b340b3a8ba65b064b593b043b490b340b064a621a321b490b043b362b062b281a271b49082b6b193b083867382739053b362732180219540b340b0647154b4909053b492b162b062753287a182a1a271762173216321645043509540b26471549253635261526052764260428732753282a1a271425173215321823052103210
private theorem box27768_15_gram46_checked : box27768_15_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram46_run (by decide +kernel)

private def box27768_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram45_right.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b0838273b34280327321b490b496b06471548273b492b062753287a1827187217321965064509640b26471549253635260526042753282a142517321823052103210))).map Grid.toRows)
private def box27768_15_gram47_run0 : Option (Grid 12) := box27768_15_gram47_run0Rows.map Grid.ofRows
private theorem box27768_15_gram47_run0_eq : (box27768_15_gram45_right.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b0838273b34280327321b490b496b06471548273b492b062753287a1827187217321965064509640b26471549253635260526042753282a142517321823052103210)) = box27768_15_gram47_run0 := by decide +kernel

private def box27768_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram47_run0.bind (run row27768Orientation.signs 19 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b083))).map Grid.toRows)
private def box27768_15_gram47_run32 : Option (Grid 12) := box27768_15_gram47_run32Rows.map Grid.ofRows
private theorem box27768_15_gram47_run32_eq : (box27768_15_gram47_run0.bind (run row27768Orientation.signs 19 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b083)) = box27768_15_gram47_run32 := by decide +kernel

private theorem box27768_15_gram47_run : box27768_15_gram45_right.bind (run row27768Orientation.signs 51 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b0838273b34280327321b490b496b06471548273b492b062753287a1827187217321965064509640b26471549253635260526042753282a142517321823052103210) = box27768_15_gram47_run32 :=
  run_from_eq row27768Orientation.signs 32 19 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b0838273b34280327321b490b496b06471548273b492b062753287a1827187217321965064509640b26471549253635260526042753282a142517321823052103210 box27768_15_gram47_run0_eq (box27768_15_gram47_run32_eq)

def box27768_15_gram47 : Tree 12 := .close 51 0x536263b9b3a8ba6596b4b364b593a653a321b490b340b064b0838032a271b490b340b064b0838273b34280327321b490b496b06471548273b492b062753287a1827187217321965064509640b26471549253635260526042753282a142517321823052103210
private theorem box27768_15_gram47_checked : box27768_15_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram47_run (by decide +kernel)

def box27768_15_gram45 : Tree 12 := .split 11 0x905380a343509150a054a45242514051954053105210 1 2 (69490877881332) box27768_15_gram46 box27768_15_gram47
private theorem box27768_15_gram45_checked : box27768_15_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram45_run box27768_15_gram45_left_eq box27768_15_gram45_right_eq box27768_15_gram46_checked box27768_15_gram47_checked

def box27768_15_gram41 : Tree 12 := .split 8 0xa321a0216372a032a271a32173213210 0 5 (110729809733630) box27768_15_gram42 box27768_15_gram45
private theorem box27768_15_gram41_checked : box27768_15_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram41_run box27768_15_gram41_left_eq box27768_15_gram41_right_eq box27768_15_gram42_checked box27768_15_gram45_checked

private def box27768_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram40_right.bind (run row27768Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27768_15_gram48_run0 : Option (Grid 12) := box27768_15_gram48_run0Rows.map Grid.ofRows
private theorem box27768_15_gram48_run0_eq : (box27768_15_gram40_right.bind (run row27768Orientation.signs 1 0x6320)) = box27768_15_gram48_run0 := by decide +kernel

private theorem box27768_15_gram48_run : box27768_15_gram40_right.bind (run row27768Orientation.signs 1 0x6320) = box27768_15_gram48_run0 :=
  box27768_15_gram48_run0_eq

private def box27768_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram48_run0 0 0 0 5 (110729809733630) false).map Grid.toRows)
private def box27768_15_gram48_left : Option (Grid 12) := box27768_15_gram48_leftRows.map Grid.ofRows
private theorem box27768_15_gram48_left_eq : splitChild? row27768Orientation.signs box27768_15_gram48_run0 0 0 0 5 (110729809733630) false = box27768_15_gram48_left := by decide +kernel

private def box27768_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram48_run0 0 0 0 5 (110729809733630) true).map Grid.toRows)
private def box27768_15_gram48_right : Option (Grid 12) := box27768_15_gram48_rightRows.map Grid.ofRows
private theorem box27768_15_gram48_right_eq : splitChild? row27768Orientation.signs box27768_15_gram48_run0 0 0 0 5 (110729809733630) true = box27768_15_gram48_right := by decide +kernel

private def box27768_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram48_left.bind (run row27768Orientation.signs 15 0xb49690539650645096409540b26490536052405142314350954053105210))).map Grid.toRows)
private def box27768_15_gram49_run0 : Option (Grid 12) := box27768_15_gram49_run0Rows.map Grid.ofRows
private theorem box27768_15_gram49_run0_eq : (box27768_15_gram48_left.bind (run row27768Orientation.signs 15 0xb49690539650645096409540b26490536052405142314350954053105210)) = box27768_15_gram49_run0 := by decide +kernel

private theorem box27768_15_gram49_run : box27768_15_gram48_left.bind (run row27768Orientation.signs 15 0xb49690539650645096409540b26490536052405142314350954053105210) = box27768_15_gram49_run0 :=
  box27768_15_gram49_run0_eq

private def box27768_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram49_run0 0 0 1 2 (85336680252424) false).map Grid.toRows)
private def box27768_15_gram49_left : Option (Grid 12) := box27768_15_gram49_leftRows.map Grid.ofRows
private theorem box27768_15_gram49_left_eq : splitChild? row27768Orientation.signs box27768_15_gram49_run0 0 0 1 2 (85336680252424) false = box27768_15_gram49_left := by decide +kernel

private def box27768_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram49_run0 0 0 1 2 (85336680252424) true).map Grid.toRows)
private def box27768_15_gram49_right : Option (Grid 12) := box27768_15_gram49_rightRows.map Grid.ofRows
private theorem box27768_15_gram49_right_eq : splitChild? row27768Orientation.signs box27768_15_gram49_run0 0 0 1 2 (85336680252424) true = box27768_15_gram49_right := by decide +kernel

private def box27768_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram49_left.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b59386738273a653b243b34287a1a321b490b296b06487a392539053a271a32173216321b490965064504350964095407154b0626152b0526052764260427532a27142517321532152103210))).map Grid.toRows)
private def box27768_15_gram50_run0 : Option (Grid 12) := box27768_15_gram50_run0Rows.map Grid.ofRows
private theorem box27768_15_gram50_run0_eq : (box27768_15_gram49_left.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b59386738273a653b243b34287a1a321b490b296b06487a392539053a271a32173216321b490965064504350964095407154b0626152b0526052764260427532a27142517321532152103210)) = box27768_15_gram50_run0 := by decide +kernel

private def box27768_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram50_run0.bind (run row27768Orientation.signs 12 0x32b8b3a882b6ba65b265b364b59386738273a653b243b342))).map Grid.toRows)
private def box27768_15_gram50_run32 : Option (Grid 12) := box27768_15_gram50_run32Rows.map Grid.ofRows
private theorem box27768_15_gram50_run32_eq : (box27768_15_gram50_run0.bind (run row27768Orientation.signs 12 0x32b8b3a882b6ba65b265b364b59386738273a653b243b342)) = box27768_15_gram50_run32 := by decide +kernel

private theorem box27768_15_gram50_run : box27768_15_gram49_left.bind (run row27768Orientation.signs 44 0x32b8b3a882b6ba65b265b364b59386738273a653b243b34287a1a321b490b296b06487a392539053a271a32173216321b490965064504350964095407154b0626152b0526052764260427532a27142517321532152103210) = box27768_15_gram50_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0x32b8b3a882b6ba65b265b364b59386738273a653b243b34287a1a321b490b296b06487a392539053a271a32173216321b490965064504350964095407154b0626152b0526052764260427532a27142517321532152103210 box27768_15_gram50_run0_eq (box27768_15_gram50_run32_eq)

def box27768_15_gram50 : Tree 12 := .close 44 0x32b8b3a882b6ba65b265b364b59386738273a653b243b34287a1a321b490b296b06487a392539053a271a32173216321b490965064504350964095407154b0626152b0526052764260427532a27142517321532152103210
private theorem box27768_15_gram50_checked : box27768_15_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram50_run (by decide +kernel)

private def box27768_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram49_right.bind (run row27768Orientation.signs 32 0x52b6b593b2838273b3427321b49082b6b296b06471548673b2437642b342753287a17321b490965064506350964071549253b0626052604287327532b03282a142518231732152103210))).map Grid.toRows)
private def box27768_15_gram51_run0 : Option (Grid 12) := box27768_15_gram51_run0Rows.map Grid.ofRows
private theorem box27768_15_gram51_run0_eq : (box27768_15_gram49_right.bind (run row27768Orientation.signs 32 0x52b6b593b2838273b3427321b49082b6b296b06471548673b2437642b342753287a17321b490965064506350964071549253b0626052604287327532b03282a142518231732152103210)) = box27768_15_gram51_run0 := by decide +kernel

private def box27768_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram51_run0.bind (run row27768Orientation.signs 5 0x52b6b593b2838273b342))).map Grid.toRows)
private def box27768_15_gram51_run32 : Option (Grid 12) := box27768_15_gram51_run32Rows.map Grid.ofRows
private theorem box27768_15_gram51_run32_eq : (box27768_15_gram51_run0.bind (run row27768Orientation.signs 5 0x52b6b593b2838273b342)) = box27768_15_gram51_run32 := by decide +kernel

private theorem box27768_15_gram51_run : box27768_15_gram49_right.bind (run row27768Orientation.signs 37 0x52b6b593b2838273b3427321b49082b6b296b06471548673b2437642b342753287a17321b490965064506350964071549253b0626052604287327532b03282a142518231732152103210) = box27768_15_gram51_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x52b6b593b2838273b3427321b49082b6b296b06471548673b2437642b342753287a17321b490965064506350964071549253b0626052604287327532b03282a142518231732152103210 box27768_15_gram51_run0_eq (box27768_15_gram51_run32_eq)

def box27768_15_gram51 : Tree 12 := .close 37 0x52b6b593b2838273b3427321b49082b6b296b06471548673b2437642b342753287a17321b490965064506350964071549253b0626052604287327532b03282a142518231732152103210
private theorem box27768_15_gram51_checked : box27768_15_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram51_run (by decide +kernel)

def box27768_15_gram49 : Tree 12 := .split 15 0xb49690539650645096409540b26490536052405142314350954053105210 1 2 (85336680252424) box27768_15_gram50 box27768_15_gram51
private theorem box27768_15_gram49_checked : box27768_15_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram49_run box27768_15_gram49_left_eq box27768_15_gram49_right_eq box27768_15_gram50_checked box27768_15_gram51_checked

private def box27768_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram48_right.bind (run row27768Orientation.signs 15 0x9053954090539540a0549053a02143509150a4757532a251405153105210))).map Grid.toRows)
private def box27768_15_gram52_run0 : Option (Grid 12) := box27768_15_gram52_run0Rows.map Grid.ofRows
private theorem box27768_15_gram52_run0_eq : (box27768_15_gram48_right.bind (run row27768Orientation.signs 15 0x9053954090539540a0549053a02143509150a4757532a251405153105210)) = box27768_15_gram52_run0 := by decide +kernel

private theorem box27768_15_gram52_run : box27768_15_gram48_right.bind (run row27768Orientation.signs 15 0x9053954090539540a0549053a02143509150a4757532a251405153105210) = box27768_15_gram52_run0 :=
  box27768_15_gram52_run0_eq

private def box27768_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram52_run0 0 0 1 2 (85336680252424) false).map Grid.toRows)
private def box27768_15_gram52_left : Option (Grid 12) := box27768_15_gram52_leftRows.map Grid.ofRows
private theorem box27768_15_gram52_left_eq : splitChild? row27768Orientation.signs box27768_15_gram52_run0 0 0 1 2 (85336680252424) false = box27768_15_gram52_left := by decide +kernel

private def box27768_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram52_run0 0 0 1 2 (85336680252424) true).map Grid.toRows)
private def box27768_15_gram52_right : Option (Grid 12) := box27768_15_gram52_rightRows.map Grid.ofRows
private theorem box27768_15_gram52_right_eq : splitChild? row27768Orientation.signs box27768_15_gram52_run0 0 0 1 2 (85336680252424) true = box27768_15_gram52_right := by decide +kernel

private def box27768_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram52_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b34287a17321b490b496b296b0647154b492b06276428732753282a1732163219650645096408230b264715480a3925361526052604275324251a321732152103210))).map Grid.toRows)
private def box27768_15_gram53_run0 : Option (Grid 12) := box27768_15_gram53_run0Rows.map Grid.ofRows
private theorem box27768_15_gram53_run0_eq : (box27768_15_gram52_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b34287a17321b490b496b296b0647154b492b06276428732753282a1732163219650645096408230b264715480a3925361526052604275324251a321732152103210)) = box27768_15_gram53_run0 := by decide +kernel

private def box27768_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram53_run0.bind (run row27768Orientation.signs 31 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b342))).map Grid.toRows)
private def box27768_15_gram53_run32 : Option (Grid 12) := box27768_15_gram53_run32Rows.map Grid.ofRows
private theorem box27768_15_gram53_run32_eq : (box27768_15_gram53_run0.bind (run row27768Orientation.signs 31 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b342)) = box27768_15_gram53_run32 := by decide +kernel

private theorem box27768_15_gram53_run : box27768_15_gram52_left.bind (run row27768Orientation.signs 63 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b34287a17321b490b496b296b0647154b492b06276428732753282a1732163219650645096408230b264715480a3925361526052604275324251a321732152103210) = box27768_15_gram53_run32 :=
  run_from_eq row27768Orientation.signs 32 31 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b34287a17321b490b496b296b0647154b492b06276428732753282a1732163219650645096408230b264715480a3925361526052604275324251a321732152103210 box27768_15_gram53_run0_eq (box27768_15_gram53_run32_eq)

def box27768_15_gram53 : Tree 12 := .close 63 0xb3a8ba65b364b593a653b362b281a321b49063b9b365b265b065b593b193b083b362b3428032b281a271b49063b982b6b19386738273b243b162b062b34287a17321b490b496b296b0647154b492b06276428732753282a1732163219650645096408230b264715480a3925361526052604275324251a321732152103210
private theorem box27768_15_gram53_checked : box27768_15_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram53_run (by decide +kernel)

private def box27768_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram52_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b593b243b3428621b49063b9b083b062b342b496b29680a3a653a3216321a021965064509640b2649253635261526052604282a1a2514251823152103210))).map Grid.toRows)
private def box27768_15_gram54_run0 : Option (Grid 12) := box27768_15_gram54_run0Rows.map Grid.ofRows
private theorem box27768_15_gram54_run0_eq : (box27768_15_gram52_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b364b593b243b3428621b49063b9b083b062b342b496b29680a3a653a3216321a021965064509640b2649253635261526052604282a1a2514251823152103210)) = box27768_15_gram54_run0 := by decide +kernel

private def box27768_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram54_run0.bind (run row27768Orientation.signs 5 0x32b8b3a882b6ba65b265))).map Grid.toRows)
private def box27768_15_gram54_run32 : Option (Grid 12) := box27768_15_gram54_run32Rows.map Grid.ofRows
private theorem box27768_15_gram54_run32_eq : (box27768_15_gram54_run0.bind (run row27768Orientation.signs 5 0x32b8b3a882b6ba65b265)) = box27768_15_gram54_run32 := by decide +kernel

private theorem box27768_15_gram54_run : box27768_15_gram52_right.bind (run row27768Orientation.signs 37 0x32b8b3a882b6ba65b265b364b593b243b3428621b49063b9b083b062b342b496b29680a3a653a3216321a021965064509640b2649253635261526052604282a1a2514251823152103210) = box27768_15_gram54_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x32b8b3a882b6ba65b265b364b593b243b3428621b49063b9b083b062b342b496b29680a3a653a3216321a021965064509640b2649253635261526052604282a1a2514251823152103210 box27768_15_gram54_run0_eq (box27768_15_gram54_run32_eq)

def box27768_15_gram54 : Tree 12 := .close 37 0x32b8b3a882b6ba65b265b364b593b243b3428621b49063b9b083b062b342b496b29680a3a653a3216321a021965064509640b2649253635261526052604282a1a2514251823152103210
private theorem box27768_15_gram54_checked : box27768_15_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram54_run (by decide +kernel)

def box27768_15_gram52 : Tree 12 := .split 15 0x9053954090539540a0549053a02143509150a4757532a251405153105210 1 2 (85336680252424) box27768_15_gram53 box27768_15_gram54
private theorem box27768_15_gram52_checked : box27768_15_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram52_run box27768_15_gram52_left_eq box27768_15_gram52_right_eq box27768_15_gram53_checked box27768_15_gram54_checked

def box27768_15_gram48 : Tree 12 := .split 1 0x6320 0 5 (110729809733630) box27768_15_gram49 box27768_15_gram52
private theorem box27768_15_gram48_checked : box27768_15_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram48_run box27768_15_gram48_left_eq box27768_15_gram48_right_eq box27768_15_gram49_checked box27768_15_gram52_checked

def box27768_15_gram40 : Tree 12 := .split 10 0x7354753273a1a3214350a271a251405153105210 1 2 (77413779066878) box27768_15_gram41 box27768_15_gram48
theorem box27768_15_gram40_checked : box27768_15_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram40_run box27768_15_gram40_left_eq box27768_15_gram40_right_eq box27768_15_gram41_checked box27768_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
