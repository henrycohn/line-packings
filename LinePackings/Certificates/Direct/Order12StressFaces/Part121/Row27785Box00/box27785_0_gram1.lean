module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.Bounds

/-! # Gram checks for row 27785 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram0_left.bind (run row27785Orientation.signs 2 0x64815481))).map Grid.toRows)
private def box27785_0_gram1_run0 : Option (Grid 12) := box27785_0_gram1_run0Rows.map Grid.ofRows
private theorem box27785_0_gram1_run0_eq : (box27785_0_gram0_left.bind (run row27785Orientation.signs 2 0x64815481)) = box27785_0_gram1_run0 := by decide +kernel

private theorem box27785_0_gram1_run : box27785_0_gram0_left.bind (run row27785Orientation.signs 2 0x64815481) = box27785_0_gram1_run0 :=
  box27785_0_gram1_run0_eq

private def box27785_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram1_run0 0 0 3 4 (92528388677380) false).map Grid.toRows)
private def box27785_0_gram1_left : Option (Grid 12) := box27785_0_gram1_leftRows.map Grid.ofRows
private theorem box27785_0_gram1_left_eq : splitChild? row27785Orientation.signs box27785_0_gram1_run0 0 0 3 4 (92528388677380) false = box27785_0_gram1_left := by decide +kernel

private def box27785_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram1_run0 0 0 3 4 (92528388677380) true).map Grid.toRows)
private def box27785_0_gram1_right : Option (Grid 12) := box27785_0_gram1_rightRows.map Grid.ofRows
private theorem box27785_0_gram1_right_eq : splitChild? row27785Orientation.signs box27785_0_gram1_run0 0 0 3 4 (92528388677380) true = box27785_0_gram1_right := by decide +kernel

private def box27785_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram1_left.bind (run row27785Orientation.signs 21 0xa794b083a9408430521080a4b193a043a05150314031428797b4b38443515341a15454a3914350435431))).map Grid.toRows)
private def box27785_0_gram2_run0 : Option (Grid 12) := box27785_0_gram2_run0Rows.map Grid.ofRows
private theorem box27785_0_gram2_run0_eq : (box27785_0_gram1_left.bind (run row27785Orientation.signs 21 0xa794b083a9408430521080a4b193a043a05150314031428797b4b38443515341a15454a3914350435431)) = box27785_0_gram2_run0 := by decide +kernel

private theorem box27785_0_gram2_run : box27785_0_gram1_left.bind (run row27785Orientation.signs 21 0xa794b083a9408430521080a4b193a043a05150314031428797b4b38443515341a15454a3914350435431) = box27785_0_gram2_run0 :=
  box27785_0_gram2_run0_eq

private def box27785_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram2_run0 0 0 4 8 (-139306940911963) false).map Grid.toRows)
private def box27785_0_gram2_left : Option (Grid 12) := box27785_0_gram2_leftRows.map Grid.ofRows
private theorem box27785_0_gram2_left_eq : splitChild? row27785Orientation.signs box27785_0_gram2_run0 0 0 4 8 (-139306940911963) false = box27785_0_gram2_left := by decide +kernel

private def box27785_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram2_run0 0 0 4 8 (-139306940911963) true).map Grid.toRows)
private def box27785_0_gram2_right : Option (Grid 12) := box27785_0_gram2_rightRows.map Grid.ofRows
private theorem box27785_0_gram2_right_eq : splitChild? row27785Orientation.signs box27785_0_gram2_run0 0 0 4 8 (-139306940911963) true = box27785_0_gram2_right := by decide +kernel

private def box27785_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram2_left.bind (run row27785Orientation.signs 32 0x736563b475a4a78484b354a37532648152818671827173515431762121b0b490218082706450b2403240813043b8428752b664a561a5a68571b480b470b460b485a475a4a784b384b184b084b483b543b0438043b481))).map Grid.toRows)
private def box27785_0_gram3_run0 : Option (Grid 12) := box27785_0_gram3_run0Rows.map Grid.ofRows
private theorem box27785_0_gram3_run0_eq : (box27785_0_gram2_left.bind (run row27785Orientation.signs 32 0x736563b475a4a78484b354a37532648152818671827173515431762121b0b490218082706450b2403240813043b8428752b664a561a5a68571b480b470b460b485a475a4a784b384b184b084b483b543b0438043b481)) = box27785_0_gram3_run0 := by decide +kernel

private def box27785_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram3_run0.bind (run row27785Orientation.signs 11 0x736563b475a4a78484b354a375326481528186718271))).map Grid.toRows)
private def box27785_0_gram3_run32 : Option (Grid 12) := box27785_0_gram3_run32Rows.map Grid.ofRows
private theorem box27785_0_gram3_run32_eq : (box27785_0_gram3_run0.bind (run row27785Orientation.signs 11 0x736563b475a4a78484b354a375326481528186718271)) = box27785_0_gram3_run32 := by decide +kernel

private theorem box27785_0_gram3_run : box27785_0_gram2_left.bind (run row27785Orientation.signs 43 0x736563b475a4a78484b354a37532648152818671827173515431762121b0b490218082706450b2403240813043b8428752b664a561a5a68571b480b470b460b485a475a4a784b384b184b084b483b543b0438043b481) = box27785_0_gram3_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0x736563b475a4a78484b354a37532648152818671827173515431762121b0b490218082706450b2403240813043b8428752b664a561a5a68571b480b470b460b485a475a4a784b384b184b084b483b543b0438043b481 box27785_0_gram3_run0_eq (box27785_0_gram3_run32_eq)

def box27785_0_gram3 : Tree 12 := .close 43 0x736563b475a4a78484b354a37532648152818671827173515431762121b0b490218082706450b2403240813043b8428752b664a561a5a68571b480b470b460b485a475a4a784b384b184b084b483b543b0438043b481
private theorem box27785_0_gram3_checked : box27785_0_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram3_run (by decide +kernel)

private def box27785_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram2_right.bind (run row27785Orientation.signs 13 0xb49075b4b043b490b084b583735173a885a475a480a4a784b184))).map Grid.toRows)
private def box27785_0_gram4_run0 : Option (Grid 12) := box27785_0_gram4_run0Rows.map Grid.ofRows
private theorem box27785_0_gram4_run0_eq : (box27785_0_gram2_right.bind (run row27785Orientation.signs 13 0xb49075b4b043b490b084b583735173a885a475a480a4a784b184)) = box27785_0_gram4_run0 := by decide +kernel

private theorem box27785_0_gram4_run : box27785_0_gram2_right.bind (run row27785Orientation.signs 13 0xb49075b4b043b490b084b583735173a885a475a480a4a784b184) = box27785_0_gram4_run0 :=
  box27785_0_gram4_run0_eq

private def box27785_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram4_run0 0 0 3 4 (75531875325228) false).map Grid.toRows)
private def box27785_0_gram4_left : Option (Grid 12) := box27785_0_gram4_leftRows.map Grid.ofRows
private theorem box27785_0_gram4_left_eq : splitChild? row27785Orientation.signs box27785_0_gram4_run0 0 0 3 4 (75531875325228) false = box27785_0_gram4_left := by decide +kernel

private def box27785_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram4_run0 0 0 3 4 (75531875325228) true).map Grid.toRows)
private def box27785_0_gram4_right : Option (Grid 12) := box27785_0_gram4_rightRows.map Grid.ofRows
private theorem box27785_0_gram4_right_eq : splitChild? row27785Orientation.signs box27785_0_gram4_run0 0 0 3 4 (75531875325228) true = box27785_0_gram4_right := by decide +kernel

private def box27785_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram4_left.bind (run row27785Orientation.signs 22 0xb76176212150b7a852b661a5ba85a68585a471a450a4a154a05454a3b59352739543a0439541534154314031))).map Grid.toRows)
private def box27785_0_gram5_run0 : Option (Grid 12) := box27785_0_gram5_run0Rows.map Grid.ofRows
private theorem box27785_0_gram5_run0_eq : (box27785_0_gram4_left.bind (run row27785Orientation.signs 22 0xb76176212150b7a852b661a5ba85a68585a471a450a4a154a05454a3b59352739543a0439541534154314031)) = box27785_0_gram5_run0 := by decide +kernel

private theorem box27785_0_gram5_run : box27785_0_gram4_left.bind (run row27785Orientation.signs 22 0xb76176212150b7a852b661a5ba85a68585a471a450a4a154a05454a3b59352739543a0439541534154314031) = box27785_0_gram5_run0 :=
  box27785_0_gram5_run0_eq

def box27785_0_gram5 : Tree 12 := .close 22 0xb76176212150b7a852b661a5ba85a68585a471a450a4a154a05454a3b59352739543a0439541534154314031
private theorem box27785_0_gram5_checked : box27785_0_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram5_run (by decide +kernel)

private def box27785_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram4_right.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072b781645142b0b49032706150ba40a3b875b473b460b4ba74b593b193b0726072b7819541b490ba4071a470a4b384b084a054b193a1439143b043904380434031))).map Grid.toRows)
private def box27785_0_gram6_run0 : Option (Grid 12) := box27785_0_gram6_run0Rows.map Grid.ofRows
private theorem box27785_0_gram6_run0_eq : (box27785_0_gram4_right.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072b781645142b0b49032706150ba40a3b875b473b460b4ba74b593b193b0726072b7819541b490ba4071a470a4b384b084a054b193a1439143b043904380434031)) = box27785_0_gram6_run0 := by decide +kernel

private def box27785_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram6_run0.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072))).map Grid.toRows)
private def box27785_0_gram6_run32 : Option (Grid 12) := box27785_0_gram6_run32Rows.map Grid.ofRows
private theorem box27785_0_gram6_run32_eq : (box27785_0_gram6_run0.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072)) = box27785_0_gram6_run32 := by decide +kernel

private def box27785_0_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram6_run32.bind (run row27785Orientation.signs 10 0x706276b1b7a8617560b475a471a470a4ba74a154))).map Grid.toRows)
private def box27785_0_gram6_run64 : Option (Grid 12) := box27785_0_gram6_run64Rows.map Grid.ofRows
private theorem box27785_0_gram6_run64_eq : (box27785_0_gram6_run32.bind (run row27785Orientation.signs 10 0x706276b1b7a8617560b475a471a470a4ba74a154)) = box27785_0_gram6_run64 := by decide +kernel

private theorem box27785_0_gram6_run : box27785_0_gram4_right.bind (run row27785Orientation.signs 74 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072b781645142b0b49032706150ba40a3b875b473b460b4ba74b593b193b0726072b7819541b490ba4071a470a4b384b084a054b193a1439143b043904380434031) = box27785_0_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 42 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072b781645142b0b49032706150ba40a3b875b473b460b4ba74b593b193b0726072b7819541b490ba4071a470a4b384b084a054b193a1439143b043904380434031 box27785_0_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 10 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072 box27785_0_gram6_run32_eq (box27785_0_gram6_run64_eq))

def box27785_0_gram6 : Tree 12 := .close 74 0x706276b1b7a8617560b475a471a470a4ba74a154a05454a3a14376b2b0727532b271735132a0b490645061502150ba40a240a3b8b7a852b660b475a471a470a4ba74a274a154a05454a35273b543a143a043b072b781645142b0b49032706150ba40a3b875b473b460b4ba74b593b193b0726072b7819541b490ba4071a470a4b384b084a054b193a1439143b043904380434031
private theorem box27785_0_gram6_checked : box27785_0_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram6_run (by decide +kernel)

def box27785_0_gram4 : Tree 12 := .split 13 0xb49075b4b043b490b084b583735173a885a475a480a4a784b184 3 4 (75531875325228) box27785_0_gram5 box27785_0_gram6
private theorem box27785_0_gram4_checked : box27785_0_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram4_run box27785_0_gram4_left_eq box27785_0_gram4_right_eq box27785_0_gram5_checked box27785_0_gram6_checked

def box27785_0_gram2 : Tree 12 := .split 21 0xa794b083a9408430521080a4b193a043a05150314031428797b4b38443515341a15454a3914350435431 4 8 (-139306940911963) box27785_0_gram3 box27785_0_gram4
private theorem box27785_0_gram2_checked : box27785_0_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram2_run box27785_0_gram2_left_eq box27785_0_gram2_right_eq box27785_0_gram3_checked box27785_0_gram4_checked

private def box27785_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram1_right.bind (run row27785Orientation.signs 25 0x73a4a784ba74b4908430a1b8a784b193b083914380438430403143b975a4a784b4908430ba93b0838043403143b9b384b483))).map Grid.toRows)
private def box27785_0_gram7_run0 : Option (Grid 12) := box27785_0_gram7_run0Rows.map Grid.ofRows
private theorem box27785_0_gram7_run0_eq : (box27785_0_gram1_right.bind (run row27785Orientation.signs 25 0x73a4a784ba74b4908430a1b8a784b193b083914380438430403143b975a4a784b4908430ba93b0838043403143b9b384b483)) = box27785_0_gram7_run0 := by decide +kernel

private theorem box27785_0_gram7_run : box27785_0_gram1_right.bind (run row27785Orientation.signs 25 0x73a4a784ba74b4908430a1b8a784b193b083914380438430403143b975a4a784b4908430ba93b0838043403143b9b384b483) = box27785_0_gram7_run0 :=
  box27785_0_gram7_run0_eq

private def box27785_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram7_run0 0 0 4 8 (-125624028339820) false).map Grid.toRows)
private def box27785_0_gram7_left : Option (Grid 12) := box27785_0_gram7_leftRows.map Grid.ofRows
private theorem box27785_0_gram7_left_eq : splitChild? row27785Orientation.signs box27785_0_gram7_run0 0 0 4 8 (-125624028339820) false = box27785_0_gram7_left := by decide +kernel

private def box27785_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram7_run0 0 0 4 8 (-125624028339820) true).map Grid.toRows)
private def box27785_0_gram7_right : Option (Grid 12) := box27785_0_gram7_rightRows.map Grid.ofRows
private theorem box27785_0_gram7_right_eq : splitChild? row27785Orientation.signs box27785_0_gram7_run0 0 0 4 8 (-125624028339820) true = box27785_0_gram7_right := by decide +kernel

private def box27785_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram7_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_0_gram8_run0 : Option (Grid 12) := box27785_0_gram8_run0Rows.map Grid.ofRows
private theorem box27785_0_gram8_run0_eq : (box27785_0_gram7_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_0_gram8_run0 := by decide +kernel

private theorem box27785_0_gram8_run : box27785_0_gram7_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_0_gram8_run0 :=
  box27785_0_gram8_run0_eq

def box27785_0_gram8 : Tree 12 := .close 1 0x8043
private theorem box27785_0_gram8_checked : box27785_0_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram8_run (by decide +kernel)

private def box27785_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram7_right.bind (run row27785Orientation.signs 28 0x21b6b276b176617575a376b27532b240324021303210a3b842b761b721b7527375313270b7a873a861a570b473a471a4ba84a784a18475a3))).map Grid.toRows)
private def box27785_0_gram9_run0 : Option (Grid 12) := box27785_0_gram9_run0Rows.map Grid.ofRows
private theorem box27785_0_gram9_run0_eq : (box27785_0_gram7_right.bind (run row27785Orientation.signs 28 0x21b6b276b176617575a376b27532b240324021303210a3b842b761b721b7527375313270b7a873a861a570b473a471a4ba84a784a18475a3)) = box27785_0_gram9_run0 := by decide +kernel

private theorem box27785_0_gram9_run : box27785_0_gram7_right.bind (run row27785Orientation.signs 28 0x21b6b276b176617575a376b27532b240324021303210a3b842b761b721b7527375313270b7a873a861a570b473a471a4ba84a784a18475a3) = box27785_0_gram9_run0 :=
  box27785_0_gram9_run0_eq

def box27785_0_gram9 : Tree 12 := .close 28 0x21b6b276b176617575a376b27532b240324021303210a3b842b761b721b7527375313270b7a873a861a570b473a471a4ba84a784a18475a3
private theorem box27785_0_gram9_checked : box27785_0_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram9_run (by decide +kernel)

def box27785_0_gram7 : Tree 12 := .split 25 0x73a4a784ba74b4908430a1b8a784b193b083914380438430403143b975a4a784b4908430ba93b0838043403143b9b384b483 4 8 (-125624028339820) box27785_0_gram8 box27785_0_gram9
private theorem box27785_0_gram7_checked : box27785_0_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram7_run box27785_0_gram7_left_eq box27785_0_gram7_right_eq box27785_0_gram8_checked box27785_0_gram9_checked

def box27785_0_gram1 : Tree 12 := .split 2 0x64815481 3 4 (92528388677380) box27785_0_gram2 box27785_0_gram7
theorem box27785_0_gram1_checked : box27785_0_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram1_run box27785_0_gram1_left_eq box27785_0_gram1_right_eq box27785_0_gram2_checked box27785_0_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
