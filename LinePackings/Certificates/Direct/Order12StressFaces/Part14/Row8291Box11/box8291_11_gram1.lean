module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.Bounds

/-! # Gram checks for row 8291 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_11_gram1_run : box8291_11_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_11_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_11_gram0_left

private def box8291_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_left 0 0 0 4 (81316881719244) false).map Grid.toRows)
private def box8291_11_gram1_left : Option (Grid 12) := box8291_11_gram1_leftRows.map Grid.ofRows
private theorem box8291_11_gram1_left_eq : splitChild? row8291Orientation.signs box8291_11_gram0_left 0 0 0 4 (81316881719244) false = box8291_11_gram1_left := by decide +kernel

private def box8291_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_left 0 0 0 4 (81316881719244) true).map Grid.toRows)
private def box8291_11_gram1_right : Option (Grid 12) := box8291_11_gram1_rightRows.map Grid.ofRows
private theorem box8291_11_gram1_right_eq : splitChild? row8291Orientation.signs box8291_11_gram0_left 0 0 0 4 (81316881719244) true = box8291_11_gram1_right := by decide +kernel

private def box8291_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240))).map Grid.toRows)
private def box8291_11_gram2_run0 : Option (Grid 12) := box8291_11_gram2_run0Rows.map Grid.ofRows
private theorem box8291_11_gram2_run0_eq : (box8291_11_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240)) = box8291_11_gram2_run0 := by decide +kernel

private theorem box8291_11_gram2_run : box8291_11_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240) = box8291_11_gram2_run0 :=
  box8291_11_gram2_run0_eq

private def box8291_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram2_run0 0 0 0 6 (70274246969371) false).map Grid.toRows)
private def box8291_11_gram2_left : Option (Grid 12) := box8291_11_gram2_leftRows.map Grid.ofRows
private theorem box8291_11_gram2_left_eq : splitChild? row8291Orientation.signs box8291_11_gram2_run0 0 0 0 6 (70274246969371) false = box8291_11_gram2_left := by decide +kernel

private def box8291_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram2_run0 0 0 0 6 (70274246969371) true).map Grid.toRows)
private def box8291_11_gram2_right : Option (Grid 12) := box8291_11_gram2_rightRows.map Grid.ofRows
private theorem box8291_11_gram2_right_eq : splitChild? row8291Orientation.signs box8291_11_gram2_run0 0 0 0 6 (70274246969371) true = box8291_11_gram2_right := by decide +kernel

private def box8291_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram2_left.bind (run row8291Orientation.signs 12 0x316063406310431060a8a09880a640a6a096a08690646320))).map Grid.toRows)
private def box8291_11_gram3_run0 : Option (Grid 12) := box8291_11_gram3_run0Rows.map Grid.ofRows
private theorem box8291_11_gram3_run0_eq : (box8291_11_gram2_left.bind (run row8291Orientation.signs 12 0x316063406310431060a8a09880a640a6a096a08690646320)) = box8291_11_gram3_run0 := by decide +kernel

private theorem box8291_11_gram3_run : box8291_11_gram2_left.bind (run row8291Orientation.signs 12 0x316063406310431060a8a09880a640a6a096a08690646320) = box8291_11_gram3_run0 :=
  box8291_11_gram3_run0_eq

def box8291_11_gram3 : Tree 12 := .close 12 0x316063406310431060a8a09880a640a6a096a08690646320
private theorem box8291_11_gram3_checked : box8291_11_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram3_run (by decide +kernel)

private def box8291_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062))).map Grid.toRows)
private def box8291_11_gram4_run0 : Option (Grid 12) := box8291_11_gram4_run0Rows.map Grid.ofRows
private theorem box8291_11_gram4_run0_eq : (box8291_11_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062)) = box8291_11_gram4_run0 := by decide +kernel

private theorem box8291_11_gram4_run : box8291_11_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062) = box8291_11_gram4_run0 :=
  box8291_11_gram4_run0_eq

private def box8291_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram4_run0 0 0 0 4 (53406426062171) false).map Grid.toRows)
private def box8291_11_gram4_left : Option (Grid 12) := box8291_11_gram4_leftRows.map Grid.ofRows
private theorem box8291_11_gram4_left_eq : splitChild? row8291Orientation.signs box8291_11_gram4_run0 0 0 0 4 (53406426062171) false = box8291_11_gram4_left := by decide +kernel

private def box8291_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram4_run0 0 0 0 4 (53406426062171) true).map Grid.toRows)
private def box8291_11_gram4_right : Option (Grid 12) := box8291_11_gram4_rightRows.map Grid.ofRows
private theorem box8291_11_gram4_right_eq : splitChild? row8291Orientation.signs box8291_11_gram4_run0 0 0 0 4 (53406426062171) true = box8291_11_gram4_right := by decide +kernel

private def box8291_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram4_left.bind (run row8291Orientation.signs 27 0x107370616170716076407130607470647083831087a976a983a0a740769883a680a6a064a3617031a3206320a0848064714332404310))).map Grid.toRows)
private def box8291_11_gram5_run0 : Option (Grid 12) := box8291_11_gram5_run0Rows.map Grid.ofRows
private theorem box8291_11_gram5_run0_eq : (box8291_11_gram4_left.bind (run row8291Orientation.signs 27 0x107370616170716076407130607470647083831087a976a983a0a740769883a680a6a064a3617031a3206320a0848064714332404310)) = box8291_11_gram5_run0 := by decide +kernel

private theorem box8291_11_gram5_run : box8291_11_gram4_left.bind (run row8291Orientation.signs 27 0x107370616170716076407130607470647083831087a976a983a0a740769883a680a6a064a3617031a3206320a0848064714332404310) = box8291_11_gram5_run0 :=
  box8291_11_gram5_run0_eq

def box8291_11_gram5 : Tree 12 := .close 27 0x107370616170716076407130607470647083831087a976a983a0a740769883a680a6a064a3617031a3206320a0848064714332404310
private theorem box8291_11_gram5_checked : box8291_11_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram5_run (by decide +kernel)

private def box8291_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram4_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a36083403240a098b487b38783a68096a28642a59084a364826087406320a31063108096a0849084608480648096a28690848296809690747043904292616341a0418041324021404310))).map Grid.toRows)
private def box8291_11_gram6_run0 : Option (Grid 12) := box8291_11_gram6_run0Rows.map Grid.ofRows
private theorem box8291_11_gram6_run0_eq : (box8291_11_gram4_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a36083403240a098b487b38783a68096a28642a59084a364826087406320a31063108096a0849084608480648096a28690848296809690747043904292616341a0418041324021404310)) = box8291_11_gram6_run0 := by decide +kernel

private def box8291_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram6_run0.bind (run row8291Orientation.signs 8 0xb2a5ba83b243a36083403240a098b487))).map Grid.toRows)
private def box8291_11_gram6_run32 : Option (Grid 12) := box8291_11_gram6_run32Rows.map Grid.ofRows
private theorem box8291_11_gram6_run32_eq : (box8291_11_gram6_run0.bind (run row8291Orientation.signs 8 0xb2a5ba83b243a36083403240a098b487)) = box8291_11_gram6_run32 := by decide +kernel

private theorem box8291_11_gram6_run : box8291_11_gram4_right.bind (run row8291Orientation.signs 40 0xb2a5ba83b243a36083403240a098b487b38783a68096a28642a59084a364826087406320a31063108096a0849084608480648096a28690848296809690747043904292616341a0418041324021404310) = box8291_11_gram6_run32 :=
  run_from_eq row8291Orientation.signs 32 8 0xb2a5ba83b243a36083403240a098b487b38783a68096a28642a59084a364826087406320a31063108096a0849084608480648096a28690848296809690747043904292616341a0418041324021404310 box8291_11_gram6_run0_eq (box8291_11_gram6_run32_eq)

def box8291_11_gram6 : Tree 12 := .close 40 0xb2a5ba83b243a36083403240a098b487b38783a68096a28642a59084a364826087406320a31063108096a0849084608480648096a28690848296809690747043904292616341a0418041324021404310
private theorem box8291_11_gram6_checked : box8291_11_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram6_run (by decide +kernel)

def box8291_11_gram4 : Tree 12 := .split 3 0x908480a68062 0 4 (53406426062171) box8291_11_gram5 box8291_11_gram6
private theorem box8291_11_gram4_checked : box8291_11_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram4_run box8291_11_gram4_left_eq box8291_11_gram4_right_eq box8291_11_gram5_checked box8291_11_gram6_checked

def box8291_11_gram2 : Tree 12 := .split 3 0x904180413240 0 6 (70274246969371) box8291_11_gram3 box8291_11_gram4
private theorem box8291_11_gram2_checked : box8291_11_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram2_run box8291_11_gram2_left_eq box8291_11_gram2_right_eq box8291_11_gram3_checked box8291_11_gram4_checked

private def box8291_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram1_right.bind (run row8291Orientation.signs 32 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a28642a582948296a28642a5829492618041403121404310a28642a58296a2868294926140312140431042a5a28690a4829492614031214043104031431040314310))).map Grid.toRows)
private def box8291_11_gram7_run0 : Option (Grid 12) := box8291_11_gram7_run0Rows.map Grid.ofRows
private theorem box8291_11_gram7_run0_eq : (box8291_11_gram1_right.bind (run row8291Orientation.signs 32 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a28642a582948296a28642a5829492618041403121404310a28642a58296a2868294926140312140431042a5a28690a4829492614031214043104031431040314310)) = box8291_11_gram7_run0 := by decide +kernel

private def box8291_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram7_run0.bind (run row8291Orientation.signs 32 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a286))).map Grid.toRows)
private def box8291_11_gram7_run32 : Option (Grid 12) := box8291_11_gram7_run32Rows.map Grid.ofRows
private theorem box8291_11_gram7_run32_eq : (box8291_11_gram7_run0.bind (run row8291Orientation.signs 32 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a286)) = box8291_11_gram7_run32 := by decide +kernel

private def box8291_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram7_run32.bind (run row8291Orientation.signs 22 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a5829490845074))).map Grid.toRows)
private def box8291_11_gram7_run64 : Option (Grid 12) := box8291_11_gram7_run64Rows.map Grid.ofRows
private theorem box8291_11_gram7_run64_eq : (box8291_11_gram7_run32.bind (run row8291Orientation.signs 22 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a5829490845074)) = box8291_11_gram7_run64 := by decide +kernel

private theorem box8291_11_gram7_run : box8291_11_gram1_right.bind (run row8291Orientation.signs 86 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a28642a582948296a28642a5829492618041403121404310a28642a58296a2868294926140312140431042a5a28690a4829492614031214043104031431040314310) = box8291_11_gram7_run64 :=
  run_from_eq row8291Orientation.signs 32 54 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a28642a582948296a28642a5829492618041403121404310a28642a58296a2868294926140312140431042a5a28690a4829492614031214043104031431040314310 box8291_11_gram7_run0_eq (run_from_eq row8291Orientation.signs 32 22 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a286 box8291_11_gram7_run32_eq (box8291_11_gram7_run64_eq))

private def box8291_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram7_run64 0 0 0 6 (80950459668566) false).map Grid.toRows)
private def box8291_11_gram7_left : Option (Grid 12) := box8291_11_gram7_leftRows.map Grid.ofRows
private theorem box8291_11_gram7_left_eq : splitChild? row8291Orientation.signs box8291_11_gram7_run64 0 0 0 6 (80950459668566) false = box8291_11_gram7_left := by decide +kernel

private def box8291_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram7_run64 0 0 0 6 (80950459668566) true).map Grid.toRows)
private def box8291_11_gram7_right : Option (Grid 12) := box8291_11_gram7_rightRows.map Grid.ofRows
private theorem box8291_11_gram7_right_eq : splitChild? row8291Orientation.signs box8291_11_gram7_run64 0 0 0 6 (80950459668566) true = box8291_11_gram7_right := by decide +kernel

private def box8291_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram7_left.bind (run row8291Orientation.signs 4 0x7251516051407130))).map Grid.toRows)
private def box8291_11_gram8_run0 : Option (Grid 12) := box8291_11_gram8_run0Rows.map Grid.ofRows
private theorem box8291_11_gram8_run0_eq : (box8291_11_gram7_left.bind (run row8291Orientation.signs 4 0x7251516051407130)) = box8291_11_gram8_run0 := by decide +kernel

private theorem box8291_11_gram8_run : box8291_11_gram7_left.bind (run row8291Orientation.signs 4 0x7251516051407130) = box8291_11_gram8_run0 :=
  box8291_11_gram8_run0_eq

def box8291_11_gram8 : Tree 12 := .close 4 0x7251516051407130
private theorem box8291_11_gram8_checked : box8291_11_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box8291_11_gram8_run (by decide +kernel)

private def box8291_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_gram7_right.bind (run row8291Orientation.signs 2 0x75425470))).map Grid.toRows)
private def box8291_11_gram9_run0 : Option (Grid 12) := box8291_11_gram9_run0Rows.map Grid.ofRows
private theorem box8291_11_gram9_run0_eq : (box8291_11_gram7_right.bind (run row8291Orientation.signs 2 0x75425470)) = box8291_11_gram9_run0 := by decide +kernel

private theorem box8291_11_gram9_run : box8291_11_gram7_right.bind (run row8291Orientation.signs 2 0x75425470) = box8291_11_gram9_run0 :=
  box8291_11_gram9_run0_eq

def box8291_11_gram9 : Tree 12 := .close 2 0x75425470
private theorem box8291_11_gram9_checked : box8291_11_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box8291_11_gram9_run (by decide +kernel)

def box8291_11_gram7 : Tree 12 := .split 86 0x65a954a975b895a860a885b785a695a454a2754250429521652187907290214085a9a28642a58294908450747243704354a251a28092a142904292618041403195217290754032402140a28642a5829490845142214043108296a28642a58294704365a254a292612140a28642a582948296a28642a5829492618041403121404310a28642a58296a2868294926140312140431042a5a28690a4829492614031214043104031431040314310 0 6 (80950459668566) box8291_11_gram8 box8291_11_gram9
private theorem box8291_11_gram7_checked : box8291_11_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box8291_11_gram7_run box8291_11_gram7_left_eq box8291_11_gram7_right_eq box8291_11_gram8_checked box8291_11_gram9_checked

def box8291_11_gram1 : Tree 12 := .split 0 0x0 0 4 (81316881719244) box8291_11_gram2 box8291_11_gram7
theorem box8291_11_gram1_checked : box8291_11_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_11_gram1_run box8291_11_gram1_left_eq box8291_11_gram1_right_eq box8291_11_gram2_checked box8291_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
