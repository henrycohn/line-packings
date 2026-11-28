module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram24_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210))).map Grid.toRows)
private def box27768_14_gram38_run0 : Option (Grid 12) := box27768_14_gram38_run0Rows.map Grid.ofRows
private theorem box27768_14_gram38_run0_eq : (box27768_14_gram24_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210)) = box27768_14_gram38_run0 := by decide +kernel

private theorem box27768_14_gram38_run : box27768_14_gram24_right.bind (run row27768Orientation.signs 10 0x7354753273a1a3214350a271a251405153105210) = box27768_14_gram38_run0 :=
  box27768_14_gram38_run0_eq

private def box27768_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram38_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27768_14_gram38_left : Option (Grid 12) := box27768_14_gram38_leftRows.map Grid.ofRows
private theorem box27768_14_gram38_left_eq : splitChild? row27768Orientation.signs box27768_14_gram38_run0 0 0 1 2 (76520715190640) false = box27768_14_gram38_left := by decide +kernel

private def box27768_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram38_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27768_14_gram38_right : Option (Grid 12) := box27768_14_gram38_rightRows.map Grid.ofRows
private theorem box27768_14_gram38_right_eq : splitChild? row27768Orientation.signs box27768_14_gram38_run0 0 0 1 2 (76520715190640) true = box27768_14_gram38_right := by decide +kernel

private def box27768_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram38_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210))).map Grid.toRows)
private def box27768_14_gram39_run0 : Option (Grid 12) := box27768_14_gram39_run0Rows.map Grid.ofRows
private theorem box27768_14_gram39_run0_eq : (box27768_14_gram38_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210)) = box27768_14_gram39_run0 := by decide +kernel

private theorem box27768_14_gram39_run : box27768_14_gram38_left.bind (run row27768Orientation.signs 8 0xa321a0216372a032a271a32173213210) = box27768_14_gram39_run0 :=
  box27768_14_gram39_run0_eq

private def box27768_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram39_run0 0 0 0 5 (109985226354600) false).map Grid.toRows)
private def box27768_14_gram39_left : Option (Grid 12) := box27768_14_gram39_leftRows.map Grid.ofRows
private theorem box27768_14_gram39_left_eq : splitChild? row27768Orientation.signs box27768_14_gram39_run0 0 0 0 5 (109985226354600) false = box27768_14_gram39_left := by decide +kernel

private def box27768_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram39_run0 0 0 0 5 (109985226354600) true).map Grid.toRows)
private def box27768_14_gram39_right : Option (Grid 12) := box27768_14_gram39_rightRows.map Grid.ofRows
private theorem box27768_14_gram39_right_eq : splitChild? row27768Orientation.signs box27768_14_gram39_run0 0 0 0 5 (109985226354600) true = box27768_14_gram39_right := by decide +kernel

private def box27768_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram39_left.bind (run row27768Orientation.signs 20 0x915471547532732163509540b2647154705490536052764275324051423143509150954053105210))).map Grid.toRows)
private def box27768_14_gram40_run0 : Option (Grid 12) := box27768_14_gram40_run0Rows.map Grid.ofRows
private theorem box27768_14_gram40_run0_eq : (box27768_14_gram39_left.bind (run row27768Orientation.signs 20 0x915471547532732163509540b2647154705490536052764275324051423143509150954053105210)) = box27768_14_gram40_run0 := by decide +kernel

private theorem box27768_14_gram40_run : box27768_14_gram39_left.bind (run row27768Orientation.signs 20 0x915471547532732163509540b2647154705490536052764275324051423143509150954053105210) = box27768_14_gram40_run0 :=
  box27768_14_gram40_run0_eq

private def box27768_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram40_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27768_14_gram40_left : Option (Grid 12) := box27768_14_gram40_leftRows.map Grid.ofRows
private theorem box27768_14_gram40_left_eq : splitChild? row27768Orientation.signs box27768_14_gram40_run0 0 0 1 2 (68563656368651) false = box27768_14_gram40_left := by decide +kernel

private def box27768_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram40_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27768_14_gram40_right : Option (Grid 12) := box27768_14_gram40_rightRows.map Grid.ofRows
private theorem box27768_14_gram40_right_eq : splitChild? row27768Orientation.signs box27768_14_gram40_run0 0 0 1 2 (68563656368651) true = box27768_14_gram40_right := by decide +kernel

private def box27768_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram40_left.bind (run row27768Orientation.signs 32 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a32196509640954082b6b176b193b78386739053b7926072b3629742763287a1a271732170219540b264715492539053635261526042753242517321532152103210))).map Grid.toRows)
private def box27768_14_gram41_run0 : Option (Grid 12) := box27768_14_gram41_run0Rows.map Grid.ofRows
private theorem box27768_14_gram41_run0_eq : (box27768_14_gram40_left.bind (run row27768Orientation.signs 32 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a32196509640954082b6b176b193b78386739053b7926072b3629742763287a1a271732170219540b264715492539053635261526042753242517321532152103210)) = box27768_14_gram41_run0 := by decide +kernel

private def box27768_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram41_run0.bind (run row27768Orientation.signs 13 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a321))).map Grid.toRows)
private def box27768_14_gram41_run32 : Option (Grid 12) := box27768_14_gram41_run32Rows.map Grid.ofRows
private theorem box27768_14_gram41_run32_eq : (box27768_14_gram41_run0.bind (run row27768Orientation.signs 13 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a321)) = box27768_14_gram41_run32 := by decide +kernel

private theorem box27768_14_gram41_run : box27768_14_gram40_left.bind (run row27768Orientation.signs 45 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a32196509640954082b6b176b193b78386739053b7926072b3629742763287a1a271732170219540b264715492539053635261526042753242517321532152103210) = box27768_14_gram41_run32 :=
  run_from_eq row27768Orientation.signs 32 13 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a32196509640954082b6b176b193b78386739053b7926072b3629742763287a1a271732170219540b264715492539053635261526042753242517321532152103210 box27768_14_gram41_run0_eq (box27768_14_gram41_run32_eq)

def box27768_14_gram41 : Tree 12 := .close 45 0xb563b36263b9b3a8ba65b365b265b593b362b2818271a621a32196509640954082b6b176b193b78386739053b7926072b3629742763287a1a271732170219540b264715492539053635261526042753242517321532152103210
private theorem box27768_14_gram41_checked : box27768_14_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram41_run (by decide +kernel)

private def box27768_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram40_right.bind (run row27768Orientation.signs 32 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193b783b08382738073b362b342763287a1732163217021b490965064504350b264b06471549053b492b06263526152605260427532425173215321925052103210))).map Grid.toRows)
private def box27768_14_gram42_run0 : Option (Grid 12) := box27768_14_gram42_run0Rows.map Grid.ofRows
private theorem box27768_14_gram42_run0_eq : (box27768_14_gram40_right.bind (run row27768Orientation.signs 32 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193b783b08382738073b362b342763287a1732163217021b490965064504350b264b06471549053b492b06263526152605260427532425173215321925052103210)) = box27768_14_gram42_run0 := by decide +kernel

private def box27768_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram42_run0.bind (run row27768Orientation.signs 18 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193))).map Grid.toRows)
private def box27768_14_gram42_run32 : Option (Grid 12) := box27768_14_gram42_run32Rows.map Grid.ofRows
private theorem box27768_14_gram42_run32_eq : (box27768_14_gram42_run0.bind (run row27768Orientation.signs 18 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193)) = box27768_14_gram42_run32 := by decide +kernel

private theorem box27768_14_gram42_run : box27768_14_gram40_right.bind (run row27768Orientation.signs 50 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193b783b08382738073b362b342763287a1732163217021b490965064504350b264b06471549053b492b06263526152605260427532425173215321925052103210) = box27768_14_gram42_run32 :=
  run_from_eq row27768Orientation.signs 32 18 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193b783b08382738073b362b342763287a1732163217021b490965064504350b264b06471549053b492b06263526152605260427532425173215321925052103210 box27768_14_gram42_run0_eq (box27768_14_gram42_run32_eq)

def box27768_14_gram42 : Tree 12 := .close 50 0x52b6b265b274b764b593b3627632b781b281b490954063b9b17696b4b764b364b064b193b783b08382738073b362b342763287a1732163217021b490965064504350b264b06471549053b492b06263526152605260427532425173215321925052103210
private theorem box27768_14_gram42_checked : box27768_14_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram42_run (by decide +kernel)

def box27768_14_gram40 : Tree 12 := .split 20 0x915471547532732163509540b2647154705490536052764275324051423143509150954053105210 1 2 (68563656368651) box27768_14_gram41 box27768_14_gram42
private theorem box27768_14_gram40_checked : box27768_14_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram40_run box27768_14_gram40_left_eq box27768_14_gram40_right_eq box27768_14_gram41_checked box27768_14_gram42_checked

private def box27768_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram39_right.bind (run row27768Orientation.signs 19 0x905387a282a195408230915480a3905343509540a05490539143a45242514051954053105210))).map Grid.toRows)
private def box27768_14_gram43_run0 : Option (Grid 12) := box27768_14_gram43_run0Rows.map Grid.ofRows
private theorem box27768_14_gram43_run0_eq : (box27768_14_gram39_right.bind (run row27768Orientation.signs 19 0x905387a282a195408230915480a3905343509540a05490539143a45242514051954053105210)) = box27768_14_gram43_run0 := by decide +kernel

private theorem box27768_14_gram43_run : box27768_14_gram39_right.bind (run row27768Orientation.signs 19 0x905387a282a195408230915480a3905343509540a05490539143a45242514051954053105210) = box27768_14_gram43_run0 :=
  box27768_14_gram43_run0_eq

private def box27768_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram43_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27768_14_gram43_left : Option (Grid 12) := box27768_14_gram43_leftRows.map Grid.ofRows
private theorem box27768_14_gram43_left_eq : splitChild? row27768Orientation.signs box27768_14_gram43_run0 0 0 1 2 (68563656368651) false = box27768_14_gram43_left := by decide +kernel

private def box27768_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram43_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27768_14_gram43_right : Option (Grid 12) := box27768_14_gram43_rightRows.map Grid.ofRows
private theorem box27768_14_gram43_right_eq : splitChild? row27768Orientation.signs box27768_14_gram43_run0 0 0 1 2 (68563656368651) true = box27768_14_gram43_right := by decide +kernel

private def box27768_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram43_left.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073b34282a18671a2717621a3217021b4907154b492b162b062753287a1a2717321632143509640b264715492536352615260527642753242517321532152103210))).map Grid.toRows)
private def box27768_14_gram44_run0 : Option (Grid 12) := box27768_14_gram44_run0Rows.map Grid.ofRows
private theorem box27768_14_gram44_run0_eq : (box27768_14_gram43_left.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073b34282a18671a2717621a3217021b4907154b492b162b062753287a1a2717321632143509640b264715492536352615260527642753242517321532152103210)) = box27768_14_gram44_run0 := by decide +kernel

private def box27768_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram44_run0.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073))).map Grid.toRows)
private def box27768_14_gram44_run32 : Option (Grid 12) := box27768_14_gram44_run32Rows.map Grid.ofRows
private theorem box27768_14_gram44_run32_eq : (box27768_14_gram44_run0.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073)) = box27768_14_gram44_run32 := by decide +kernel

private def box27768_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram44_run32.bind (run row27768Orientation.signs 1 0xb1a8))).map Grid.toRows)
private def box27768_14_gram44_run64 : Option (Grid 12) := box27768_14_gram44_run64Rows.map Grid.ofRows
private theorem box27768_14_gram44_run64_eq : (box27768_14_gram44_run32.bind (run row27768Orientation.signs 1 0xb1a8)) = box27768_14_gram44_run64 := by decide +kernel

private theorem box27768_14_gram44_run : box27768_14_gram43_left.bind (run row27768Orientation.signs 65 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073b34282a18671a2717621a3217021b4907154b492b162b062753287a1a2717321632143509640b264715492536352615260527642753242517321532152103210) = box27768_14_gram44_run64 :=
  run_from_eq row27768Orientation.signs 32 33 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073b34282a18671a2717621a3217021b4907154b492b162b062753287a1a2717321632143509640b264715492536352615260527642753242517321532152103210 box27768_14_gram44_run0_eq (run_from_eq row27768Orientation.signs 32 1 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073 box27768_14_gram44_run32_eq (box27768_14_gram44_run64_eq))

def box27768_14_gram44 : Tree 12 := .close 65 0xb1a8b176ba65b764b593ba836453b3627632b781b281b49063b9b3a882b6ba65b764b593b043b362b162b062b281a621a3219650b193b362b340b3a882b6b0838073b34282a18671a2717621a3217021b4907154b492b162b062753287a1a2717321632143509640b264715492536352615260527642753242517321532152103210
private theorem box27768_14_gram44_checked : box27768_14_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram44_run (by decide +kernel)

private def box27768_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram43_right.bind (run row27768Orientation.signs 32 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a1867176217321b4907154b0838273b492b162b0627532803287a182a1a271827173216321965064509640b26471549253615260527642604275324251732152103210))).map Grid.toRows)
private def box27768_14_gram45_run0 : Option (Grid 12) := box27768_14_gram45_run0Rows.map Grid.ofRows
private theorem box27768_14_gram45_run0_eq : (box27768_14_gram43_right.bind (run row27768Orientation.signs 32 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a1867176217321b4907154b0838273b492b162b0627532803287a182a1a271827173216321965064509640b26471549253615260527642604275324251732152103210)) = box27768_14_gram45_run0 := by decide +kernel

private def box27768_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram45_run0.bind (run row27768Orientation.signs 32 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a18671))).map Grid.toRows)
private def box27768_14_gram45_run32 : Option (Grid 12) := box27768_14_gram45_run32Rows.map Grid.ofRows
private theorem box27768_14_gram45_run32_eq : (box27768_14_gram45_run0.bind (run row27768Orientation.signs 32 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a18671)) = box27768_14_gram45_run32 := by decide +kernel

private def box27768_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram45_run32.bind (run row27768Orientation.signs 16 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4))).map Grid.toRows)
private def box27768_14_gram45_run64 : Option (Grid 12) := box27768_14_gram45_run64Rows.map Grid.ofRows
private theorem box27768_14_gram45_run64_eq : (box27768_14_gram45_run32.bind (run row27768Orientation.signs 16 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4)) = box27768_14_gram45_run64 := by decide +kernel

private theorem box27768_14_gram45_run : box27768_14_gram43_right.bind (run row27768Orientation.signs 80 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a1867176217321b4907154b0838273b492b162b0627532803287a182a1a271827173216321965064509640b26471549253615260527642604275324251732152103210) = box27768_14_gram45_run64 :=
  run_from_eq row27768Orientation.signs 32 48 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a1867176217321b4907154b0838273b492b162b0627532803287a182a1a271827173216321965064509640b26471549253615260527642604275324251732152103210 box27768_14_gram45_run0_eq (run_from_eq row27768Orientation.signs 32 16 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a18671 box27768_14_gram45_run32_eq (box27768_14_gram45_run64_eq))

def box27768_14_gram45 : Tree 12 := .close 80 0xb265b574b274b764b5627632b781b2818261b49086b963b998b682b6b17696b4b764b364b264b0647154b19381938273b0439832753287a1b781867176217321b490b34086b998b6b764b0647154b193b0838273b34298327532803287a1867176217321b4907154b0838273b492b162b0627532803287a182a1a271827173216321965064509640b26471549253615260527642604275324251732152103210
private theorem box27768_14_gram45_checked : box27768_14_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram45_run (by decide +kernel)

def box27768_14_gram43 : Tree 12 := .split 19 0x905387a282a195408230915480a3905343509540a05490539143a45242514051954053105210 1 2 (68563656368651) box27768_14_gram44 box27768_14_gram45
private theorem box27768_14_gram43_checked : box27768_14_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram43_run box27768_14_gram43_left_eq box27768_14_gram43_right_eq box27768_14_gram44_checked box27768_14_gram45_checked

def box27768_14_gram39 : Tree 12 := .split 8 0xa321a0216372a032a271a32173213210 0 5 (109985226354600) box27768_14_gram40 box27768_14_gram43
private theorem box27768_14_gram39_checked : box27768_14_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram39_run box27768_14_gram39_left_eq box27768_14_gram39_right_eq box27768_14_gram40_checked box27768_14_gram43_checked

private def box27768_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram38_right.bind (run row27768Orientation.signs 4 0x4251632052103210))).map Grid.toRows)
private def box27768_14_gram46_run0 : Option (Grid 12) := box27768_14_gram46_run0Rows.map Grid.ofRows
private theorem box27768_14_gram46_run0_eq : (box27768_14_gram38_right.bind (run row27768Orientation.signs 4 0x4251632052103210)) = box27768_14_gram46_run0 := by decide +kernel

private theorem box27768_14_gram46_run : box27768_14_gram38_right.bind (run row27768Orientation.signs 4 0x4251632052103210) = box27768_14_gram46_run0 :=
  box27768_14_gram46_run0_eq

private def box27768_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram46_run0 0 0 0 5 (109985226354600) false).map Grid.toRows)
private def box27768_14_gram46_left : Option (Grid 12) := box27768_14_gram46_leftRows.map Grid.ofRows
private theorem box27768_14_gram46_left_eq : splitChild? row27768Orientation.signs box27768_14_gram46_run0 0 0 0 5 (109985226354600) false = box27768_14_gram46_left := by decide +kernel

private def box27768_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram46_run0 0 0 0 5 (109985226354600) true).map Grid.toRows)
private def box27768_14_gram46_right : Option (Grid 12) := box27768_14_gram46_rightRows.map Grid.ofRows
private theorem box27768_14_gram46_right_eq : splitChild? row27768Orientation.signs box27768_14_gram46_run0 0 0 0 5 (109985226354600) true = box27768_14_gram46_right := by decide +kernel

private def box27768_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram46_left.bind (run row27768Orientation.signs 32 0xb296b064b062b49096509540b296b0649253965096409053b0629540b296905396509640954071549053753273219540b49671549253905375327321965064504350964095406340b264905360526042405142314350954053105210))).map Grid.toRows)
private def box27768_14_gram47_run0 : Option (Grid 12) := box27768_14_gram47_run0Rows.map Grid.ofRows
private theorem box27768_14_gram47_run0_eq : (box27768_14_gram46_left.bind (run row27768Orientation.signs 32 0xb296b064b062b49096509540b296b0649253965096409053b0629540b296905396509640954071549053753273219540b49671549253905375327321965064504350964095406340b264905360526042405142314350954053105210)) = box27768_14_gram47_run0 := by decide +kernel

private def box27768_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram47_run0.bind (run row27768Orientation.signs 14 0xb296b064b062b49096509540b296b0649253965096409053b0629540))).map Grid.toRows)
private def box27768_14_gram47_run32 : Option (Grid 12) := box27768_14_gram47_run32Rows.map Grid.ofRows
private theorem box27768_14_gram47_run32_eq : (box27768_14_gram47_run0.bind (run row27768Orientation.signs 14 0xb296b064b062b49096509540b296b0649253965096409053b0629540)) = box27768_14_gram47_run32 := by decide +kernel

private theorem box27768_14_gram47_run : box27768_14_gram46_left.bind (run row27768Orientation.signs 46 0xb296b064b062b49096509540b296b0649253965096409053b0629540b296905396509640954071549053753273219540b49671549253905375327321965064504350964095406340b264905360526042405142314350954053105210) = box27768_14_gram47_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0xb296b064b062b49096509540b296b0649253965096409053b0629540b296905396509640954071549053753273219540b49671549253905375327321965064504350964095406340b264905360526042405142314350954053105210 box27768_14_gram47_run0_eq (box27768_14_gram47_run32_eq)

private def box27768_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram47_run32 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27768_14_gram47_left : Option (Grid 12) := box27768_14_gram47_leftRows.map Grid.ofRows
private theorem box27768_14_gram47_left_eq : splitChild? row27768Orientation.signs box27768_14_gram47_run32 0 0 1 2 (84477774012628) false = box27768_14_gram47_left := by decide +kernel

private def box27768_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram47_run32 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27768_14_gram47_right : Option (Grid 12) := box27768_14_gram47_rightRows.map Grid.ofRows
private theorem box27768_14_gram47_right_eq : splitChild? row27768Orientation.signs box27768_14_gram47_run32 0 0 1 2 (84477774012628) true = box27768_14_gram47_right := by decide +kernel

private def box27768_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram47_left.bind (run row27768Orientation.signs 32 0x8632826186b963b998b696b4b36486738273b342983287a182a1a27176217321b490965064509540b064715492539053b0626352615260527642604275324251823173215321b49052103210))).map Grid.toRows)
private def box27768_14_gram48_run0 : Option (Grid 12) := box27768_14_gram48_run0Rows.map Grid.ofRows
private theorem box27768_14_gram48_run0_eq : (box27768_14_gram47_left.bind (run row27768Orientation.signs 32 0x8632826186b963b998b696b4b36486738273b342983287a182a1a27176217321b490965064509540b064715492539053b0626352615260527642604275324251823173215321b49052103210)) = box27768_14_gram48_run0 := by decide +kernel

private def box27768_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram48_run0.bind (run row27768Orientation.signs 6 0x8632826186b963b998b696b4))).map Grid.toRows)
private def box27768_14_gram48_run32 : Option (Grid 12) := box27768_14_gram48_run32Rows.map Grid.ofRows
private theorem box27768_14_gram48_run32_eq : (box27768_14_gram48_run0.bind (run row27768Orientation.signs 6 0x8632826186b963b998b696b4)) = box27768_14_gram48_run32 := by decide +kernel

private theorem box27768_14_gram48_run : box27768_14_gram47_left.bind (run row27768Orientation.signs 38 0x8632826186b963b998b696b4b36486738273b342983287a182a1a27176217321b490965064509540b064715492539053b0626352615260527642604275324251823173215321b49052103210) = box27768_14_gram48_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x8632826186b963b998b696b4b36486738273b342983287a182a1a27176217321b490965064509540b064715492539053b0626352615260527642604275324251823173215321b49052103210 box27768_14_gram48_run0_eq (box27768_14_gram48_run32_eq)

def box27768_14_gram48 : Tree 12 := .close 38 0x8632826186b963b998b696b4b36486738273b342983287a182a1a27176217321b490965064509540b064715492539053b0626352615260527642604275324251823173215321b49052103210
private theorem box27768_14_gram48_checked : box27768_14_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram48_run (by decide +kernel)

private def box27768_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram47_right.bind (run row27768Orientation.signs 31 0xb3a8b396ba6596b4b364b593a653b342a321b4909650645063b9b265b065b593b083b24363526052b3426042803282a1a271827142518231b49052103210))).map Grid.toRows)
private def box27768_14_gram49_run0 : Option (Grid 12) := box27768_14_gram49_run0Rows.map Grid.ofRows
private theorem box27768_14_gram49_run0_eq : (box27768_14_gram47_right.bind (run row27768Orientation.signs 31 0xb3a8b396ba6596b4b364b593a653b342a321b4909650645063b9b265b065b593b083b24363526052b3426042803282a1a271827142518231b49052103210)) = box27768_14_gram49_run0 := by decide +kernel

private theorem box27768_14_gram49_run : box27768_14_gram47_right.bind (run row27768Orientation.signs 31 0xb3a8b396ba6596b4b364b593a653b342a321b4909650645063b9b265b065b593b083b24363526052b3426042803282a1a271827142518231b49052103210) = box27768_14_gram49_run0 :=
  box27768_14_gram49_run0_eq

def box27768_14_gram49 : Tree 12 := .close 31 0xb3a8b396ba6596b4b364b593a653b342a321b4909650645063b9b265b065b593b083b24363526052b3426042803282a1a271827142518231b49052103210
private theorem box27768_14_gram49_checked : box27768_14_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram49_run (by decide +kernel)

def box27768_14_gram47 : Tree 12 := .split 46 0xb296b064b062b49096509540b296b0649253965096409053b0629540b296905396509640954071549053753273219540b49671549253905375327321965064504350964095406340b264905360526042405142314350954053105210 1 2 (84477774012628) box27768_14_gram48 box27768_14_gram49
private theorem box27768_14_gram47_checked : box27768_14_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram47_run box27768_14_gram47_left_eq box27768_14_gram47_right_eq box27768_14_gram48_checked box27768_14_gram49_checked

private def box27768_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram46_right.bind (run row27768Orientation.signs 14 0x9053954090539540a054a02190539143a452a2514051435053105210))).map Grid.toRows)
private def box27768_14_gram50_run0 : Option (Grid 12) := box27768_14_gram50_run0Rows.map Grid.ofRows
private theorem box27768_14_gram50_run0_eq : (box27768_14_gram46_right.bind (run row27768Orientation.signs 14 0x9053954090539540a054a02190539143a452a2514051435053105210)) = box27768_14_gram50_run0 := by decide +kernel

private theorem box27768_14_gram50_run : box27768_14_gram46_right.bind (run row27768Orientation.signs 14 0x9053954090539540a054a02190539143a452a2514051435053105210) = box27768_14_gram50_run0 :=
  box27768_14_gram50_run0_eq

private def box27768_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram50_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27768_14_gram50_left : Option (Grid 12) := box27768_14_gram50_leftRows.map Grid.ofRows
private theorem box27768_14_gram50_left_eq : splitChild? row27768Orientation.signs box27768_14_gram50_run0 0 0 1 2 (84477774012628) false = box27768_14_gram50_left := by decide +kernel

private def box27768_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram50_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27768_14_gram50_right : Option (Grid 12) := box27768_14_gram50_rightRows.map Grid.ofRows
private theorem box27768_14_gram50_right_eq : splitChild? row27768Orientation.signs box27768_14_gram50_run0 0 0 1 2 (84477774012628) true = box27768_14_gram50_right := by decide +kernel

private def box27768_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram50_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342803287a187218621a3217321b490b496b296b162b06282a1a27163219650645096408230b264b064715480a3925361526052604275324251a321732152103210))).map Grid.toRows)
private def box27768_14_gram51_run0 : Option (Grid 12) := box27768_14_gram51_run0Rows.map Grid.ofRows
private theorem box27768_14_gram51_run0_eq : (box27768_14_gram50_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342803287a187218621a3217321b490b496b296b162b06282a1a27163219650645096408230b264b064715480a3925361526052604275324251a321732152103210)) = box27768_14_gram51_run0 := by decide +kernel

private def box27768_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram51_run0.bind (run row27768Orientation.signs 16 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342))).map Grid.toRows)
private def box27768_14_gram51_run32 : Option (Grid 12) := box27768_14_gram51_run32Rows.map Grid.ofRows
private theorem box27768_14_gram51_run32_eq : (box27768_14_gram51_run0.bind (run row27768Orientation.signs 16 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342)) = box27768_14_gram51_run32 := by decide +kernel

private theorem box27768_14_gram51_run : box27768_14_gram50_left.bind (run row27768Orientation.signs 48 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342803287a187218621a3217321b490b496b296b162b06282a1a27163219650645096408230b264b064715480a3925361526052604275324251a321732152103210) = box27768_14_gram51_run32 :=
  run_from_eq row27768Orientation.signs 32 16 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342803287a187218621a3217321b490b496b296b162b06282a1a27163219650645096408230b264b064715480a3925361526052604275324251a321732152103210 box27768_14_gram51_run0_eq (box27768_14_gram51_run32_eq)

def box27768_14_gram51 : Tree 12 := .close 48 0xb3a8ba65b364b593b362b281b49063b982b6b065b593b193b0838273a653b342803287a187218621a3217321b490b496b296b162b06282a1a27163219650645096408230b264b064715480a3925361526052604275324251a321732152103210
private theorem box27768_14_gram51_checked : box27768_14_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram51_run (by decide +kernel)

private def box27768_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram50_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b342b49082b6b496b296b083a653b0628621a32163214321965064509640b2649253615260526042803282a18271a2514251823152103210))).map Grid.toRows)
private def box27768_14_gram52_run0 : Option (Grid 12) := box27768_14_gram52_run0Rows.map Grid.ofRows
private theorem box27768_14_gram52_run0_eq : (box27768_14_gram50_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b342b49082b6b496b296b083a653b0628621a32163214321965064509640b2649253615260526042803282a18271a2514251823152103210)) = box27768_14_gram52_run0 := by decide +kernel

private def box27768_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram52_run0.bind (run row27768Orientation.signs 3 0x32b8b3a882b6))).map Grid.toRows)
private def box27768_14_gram52_run32 : Option (Grid 12) := box27768_14_gram52_run32Rows.map Grid.ofRows
private theorem box27768_14_gram52_run32_eq : (box27768_14_gram52_run0.bind (run row27768Orientation.signs 3 0x32b8b3a882b6)) = box27768_14_gram52_run32 := by decide +kernel

private theorem box27768_14_gram52_run : box27768_14_gram50_right.bind (run row27768Orientation.signs 35 0x32b8b3a882b6ba65b265b593b283b342b49082b6b496b296b083a653b0628621a32163214321965064509640b2649253615260526042803282a18271a2514251823152103210) = box27768_14_gram52_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x32b8b3a882b6ba65b265b593b283b342b49082b6b496b296b083a653b0628621a32163214321965064509640b2649253615260526042803282a18271a2514251823152103210 box27768_14_gram52_run0_eq (box27768_14_gram52_run32_eq)

def box27768_14_gram52 : Tree 12 := .close 35 0x32b8b3a882b6ba65b265b593b283b342b49082b6b496b296b083a653b0628621a32163214321965064509640b2649253615260526042803282a18271a2514251823152103210
private theorem box27768_14_gram52_checked : box27768_14_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram52_run (by decide +kernel)

def box27768_14_gram50 : Tree 12 := .split 14 0x9053954090539540a054a02190539143a452a2514051435053105210 1 2 (84477774012628) box27768_14_gram51 box27768_14_gram52
private theorem box27768_14_gram50_checked : box27768_14_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram50_run box27768_14_gram50_left_eq box27768_14_gram50_right_eq box27768_14_gram51_checked box27768_14_gram52_checked

def box27768_14_gram46 : Tree 12 := .split 4 0x4251632052103210 0 5 (109985226354600) box27768_14_gram47 box27768_14_gram50
private theorem box27768_14_gram46_checked : box27768_14_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram46_run box27768_14_gram46_left_eq box27768_14_gram46_right_eq box27768_14_gram47_checked box27768_14_gram50_checked

def box27768_14_gram38 : Tree 12 := .split 10 0x7354753273a1a3214350a271a251405153105210 1 2 (76520715190640) box27768_14_gram39 box27768_14_gram46
theorem box27768_14_gram38_checked : box27768_14_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram38_run box27768_14_gram38_left_eq box27768_14_gram38_right_eq box27768_14_gram39_checked box27768_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
