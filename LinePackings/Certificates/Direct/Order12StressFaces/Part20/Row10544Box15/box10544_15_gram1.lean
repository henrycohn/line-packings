module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.Bounds

/-! # Gram checks for row 10544 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10544_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram0_left.bind (run row10544Orientation.signs 4 0x8143431040314310))).map Grid.toRows)
private def box10544_15_gram1_run0 : Option (Grid 12) := box10544_15_gram1_run0Rows.map Grid.ofRows
private theorem box10544_15_gram1_run0_eq : (box10544_15_gram0_left.bind (run row10544Orientation.signs 4 0x8143431040314310)) = box10544_15_gram1_run0 := by decide +kernel

private theorem box10544_15_gram1_run : box10544_15_gram0_left.bind (run row10544Orientation.signs 4 0x8143431040314310) = box10544_15_gram1_run0 :=
  box10544_15_gram1_run0_eq

private def box10544_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram1_run0 0 0 4 7 (-97574272442934) false).map Grid.toRows)
private def box10544_15_gram1_left : Option (Grid 12) := box10544_15_gram1_leftRows.map Grid.ofRows
private theorem box10544_15_gram1_left_eq : splitChild? row10544Orientation.signs box10544_15_gram1_run0 0 0 4 7 (-97574272442934) false = box10544_15_gram1_left := by decide +kernel

private def box10544_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram1_run0 0 0 4 7 (-97574272442934) true).map Grid.toRows)
private def box10544_15_gram1_right : Option (Grid 12) := box10544_15_gram1_rightRows.map Grid.ofRows
private theorem box10544_15_gram1_right_eq : splitChild? row10544Orientation.signs box10544_15_gram1_run0 0 0 4 7 (-97574272442934) true = box10544_15_gram1_right := by decide +kernel

private def box10544_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram1_left.bind (run row10544Orientation.signs 2 0x649886b9))).map Grid.toRows)
private def box10544_15_gram2_run0 : Option (Grid 12) := box10544_15_gram2_run0Rows.map Grid.ofRows
private theorem box10544_15_gram2_run0_eq : (box10544_15_gram1_left.bind (run row10544Orientation.signs 2 0x649886b9)) = box10544_15_gram2_run0 := by decide +kernel

private theorem box10544_15_gram2_run : box10544_15_gram1_left.bind (run row10544Orientation.signs 2 0x649886b9) = box10544_15_gram2_run0 :=
  box10544_15_gram2_run0_eq

private def box10544_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram2_run0 0 0 7 8 (73607470067055) false).map Grid.toRows)
private def box10544_15_gram2_left : Option (Grid 12) := box10544_15_gram2_leftRows.map Grid.ofRows
private theorem box10544_15_gram2_left_eq : splitChild? row10544Orientation.signs box10544_15_gram2_run0 0 0 7 8 (73607470067055) false = box10544_15_gram2_left := by decide +kernel

private def box10544_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram2_run0 0 0 7 8 (73607470067055) true).map Grid.toRows)
private def box10544_15_gram2_right : Option (Grid 12) := box10544_15_gram2_rightRows.map Grid.ofRows
private theorem box10544_15_gram2_right_eq : splitChild? row10544Orientation.signs box10544_15_gram2_run0 0 0 7 8 (73607470067055) true = box10544_15_gram2_right := by decide +kernel

private def box10544_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram2_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387))).map Grid.toRows)
private def box10544_15_gram3_run0 : Option (Grid 12) := box10544_15_gram3_run0Rows.map Grid.ofRows
private theorem box10544_15_gram3_run0_eq : (box10544_15_gram2_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387)) = box10544_15_gram3_run0 := by decide +kernel

private theorem box10544_15_gram3_run : box10544_15_gram2_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387) = box10544_15_gram3_run0 :=
  box10544_15_gram3_run0_eq

def box10544_15_gram3 : Tree 12 := .close 4 0xb873b38787b3b387
private theorem box10544_15_gram3_checked : box10544_15_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram3_run (by decide +kernel)

private def box10544_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram2_right.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a04140314310649874868694a194a97464987486869497846498748686944031431064988694649886944031649842b68694718343919031a6876487b387638791848174))).map Grid.toRows)
private def box10544_15_gram4_run0 : Option (Grid 12) := box10544_15_gram4_run0Rows.map Grid.ofRows
private theorem box10544_15_gram4_run0_eq : (box10544_15_gram2_right.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a04140314310649874868694a194a97464987486869497846498748686944031431064988694649886944031649842b68694718343919031a6876487b387638791848174)) = box10544_15_gram4_run0 := by decide +kernel

private def box10544_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram4_run0.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a0414031))).map Grid.toRows)
private def box10544_15_gram4_run32 : Option (Grid 12) := box10544_15_gram4_run32Rows.map Grid.ofRows
private theorem box10544_15_gram4_run32_eq : (box10544_15_gram4_run0.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a0414031)) = box10544_15_gram4_run32 := by decide +kernel

private def box10544_15_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram4_run32.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486))).map Grid.toRows)
private def box10544_15_gram4_run64 : Option (Grid 12) := box10544_15_gram4_run64Rows.map Grid.ofRows
private theorem box10544_15_gram4_run64_eq : (box10544_15_gram4_run32.bind (run row10544Orientation.signs 32 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486)) = box10544_15_gram4_run64 := by decide +kernel

private def box10544_15_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram4_run64.bind (run row10544Orientation.signs 5 0x63b8649842874296a086))).map Grid.toRows)
private def box10544_15_gram4_run96 : Option (Grid 12) := box10544_15_gram4_run96Rows.map Grid.ofRows
private theorem box10544_15_gram4_run96_eq : (box10544_15_gram4_run64.bind (run row10544Orientation.signs 5 0x63b8649842874296a086)) = box10544_15_gram4_run96 := by decide +kernel

private theorem box10544_15_gram4_run : box10544_15_gram2_right.bind (run row10544Orientation.signs 101 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a04140314310649874868694a194a97464987486869497846498748686944031431064988694649886944031649842b68694718343919031a6876487b387638791848174) = box10544_15_gram4_run96 :=
  run_from_eq row10544Orientation.signs 32 69 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a04140314310649874868694a194a97464987486869497846498748686944031431064988694649886944031649842b68694718343919031a6876487b387638791848174 box10544_15_gram4_run0_eq (run_from_eq row10544Orientation.signs 32 37 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a0414031 box10544_15_gram4_run32_eq (run_from_eq row10544Orientation.signs 32 5 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486 box10544_15_gram4_run64_eq (box10544_15_gram4_run96_eq)))

private def box10544_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram4_run96 0 0 4 7 (-119053369536814) false).map Grid.toRows)
private def box10544_15_gram4_left : Option (Grid 12) := box10544_15_gram4_leftRows.map Grid.ofRows
private theorem box10544_15_gram4_left_eq : splitChild? row10544Orientation.signs box10544_15_gram4_run96 0 0 4 7 (-119053369536814) false = box10544_15_gram4_left := by decide +kernel

private def box10544_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram4_run96 0 0 4 7 (-119053369536814) true).map Grid.toRows)
private def box10544_15_gram4_right : Option (Grid 12) := box10544_15_gram4_rightRows.map Grid.ofRows
private theorem box10544_15_gram4_right_eq : splitChild? row10544Orientation.signs box10544_15_gram4_run96 0 0 4 7 (-119053369536814) true = box10544_15_gram4_right := by decide +kernel

private def box10544_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_15_gram5_run0 : Option (Grid 12) := box10544_15_gram5_run0Rows.map Grid.ofRows
private theorem box10544_15_gram5_run0_eq : (box10544_15_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_15_gram5_run0 := by decide +kernel

private theorem box10544_15_gram5_run : box10544_15_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_15_gram5_run0 :=
  box10544_15_gram5_run0_eq

def box10544_15_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_15_gram5_checked : box10544_15_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram5_run (by decide +kernel)

private def box10544_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram4_right.bind (run row10544Orientation.signs 32 0x43b9b3984398b98686949384b94343919310431064984098b38787948694976480a3906292717261403161302130649863a721976387a08687948694978461846084a674a864976480a3726192313240613021304310))).map Grid.toRows)
private def box10544_15_gram6_run0 : Option (Grid 12) := box10544_15_gram6_run0Rows.map Grid.ofRows
private theorem box10544_15_gram6_run0_eq : (box10544_15_gram4_right.bind (run row10544Orientation.signs 32 0x43b9b3984398b98686949384b94343919310431064984098b38787948694976480a3906292717261403161302130649863a721976387a08687948694978461846084a674a864976480a3726192313240613021304310)) = box10544_15_gram6_run0 := by decide +kernel

private def box10544_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram6_run0.bind (run row10544Orientation.signs 11 0x43b9b3984398b98686949384b9434391931043106498))).map Grid.toRows)
private def box10544_15_gram6_run32 : Option (Grid 12) := box10544_15_gram6_run32Rows.map Grid.ofRows
private theorem box10544_15_gram6_run32_eq : (box10544_15_gram6_run0.bind (run row10544Orientation.signs 11 0x43b9b3984398b98686949384b9434391931043106498)) = box10544_15_gram6_run32 := by decide +kernel

private theorem box10544_15_gram6_run : box10544_15_gram4_right.bind (run row10544Orientation.signs 43 0x43b9b3984398b98686949384b94343919310431064984098b38787948694976480a3906292717261403161302130649863a721976387a08687948694978461846084a674a864976480a3726192313240613021304310) = box10544_15_gram6_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x43b9b3984398b98686949384b94343919310431064984098b38787948694976480a3906292717261403161302130649863a721976387a08687948694978461846084a674a864976480a3726192313240613021304310 box10544_15_gram6_run0_eq (box10544_15_gram6_run32_eq)

def box10544_15_gram6 : Tree 12 := .close 43 0x43b9b3984398b98686949384b94343919310431064984098b38787948694976480a3906292717261403161302130649863a721976387a08687948694978461846084a674a864976480a3726192313240613021304310
private theorem box10544_15_gram6_checked : box10544_15_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram6_run (by decide +kernel)

def box10544_15_gram4 : Tree 12 := .split 101 0x63b8649842874296a086869461846084a6749271726140318260324061302130431063b864984296869497846184608480a392717261403182a0326061302130431063b872a864987486a286a0868694978461846084a674a86482a03260613063b864987486a286a08686946084a674a864403182a0431064987486a286a08686946084a674a04140314310649874868694a194a97464987486869497846498748686944031431064988694649886944031649842b68694718343919031a6876487b387638791848174 4 7 (-119053369536814) box10544_15_gram5 box10544_15_gram6
private theorem box10544_15_gram4_checked : box10544_15_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram4_run box10544_15_gram4_left_eq box10544_15_gram4_right_eq box10544_15_gram5_checked box10544_15_gram6_checked

def box10544_15_gram2 : Tree 12 := .split 2 0x649886b9 7 8 (73607470067055) box10544_15_gram3 box10544_15_gram4
private theorem box10544_15_gram2_checked : box10544_15_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_15_gram2_run box10544_15_gram2_left_eq box10544_15_gram2_right_eq box10544_15_gram3_checked box10544_15_gram4_checked

private theorem box10544_15_gram7_run : box10544_15_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_15_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_15_gram1_right

private def box10544_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram1_right 0 0 7 8 (73607470067055) false).map Grid.toRows)
private def box10544_15_gram7_left : Option (Grid 12) := box10544_15_gram7_leftRows.map Grid.ofRows
private theorem box10544_15_gram7_left_eq : splitChild? row10544Orientation.signs box10544_15_gram1_right 0 0 7 8 (73607470067055) false = box10544_15_gram7_left := by decide +kernel

private def box10544_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram1_right 0 0 7 8 (73607470067055) true).map Grid.toRows)
private def box10544_15_gram7_right : Option (Grid 12) := box10544_15_gram7_rightRows.map Grid.ofRows
private theorem box10544_15_gram7_right_eq : splitChild? row10544Orientation.signs box10544_15_gram1_right 0 0 7 8 (73607470067055) true = box10544_15_gram7_right := by decide +kernel

private def box10544_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram7_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387))).map Grid.toRows)
private def box10544_15_gram8_run0 : Option (Grid 12) := box10544_15_gram8_run0Rows.map Grid.ofRows
private theorem box10544_15_gram8_run0_eq : (box10544_15_gram7_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387)) = box10544_15_gram8_run0 := by decide +kernel

private theorem box10544_15_gram8_run : box10544_15_gram7_left.bind (run row10544Orientation.signs 4 0xb873b38787b3b387) = box10544_15_gram8_run0 :=
  box10544_15_gram8_run0_eq

def box10544_15_gram8 : Tree 12 := .close 4 0xb873b38787b3b387
private theorem box10544_15_gram8_checked : box10544_15_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram8_run (by decide +kernel)

private def box10544_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387))).map Grid.toRows)
private def box10544_15_gram9_run0 : Option (Grid 12) := box10544_15_gram9_run0Rows.map Grid.ofRows
private theorem box10544_15_gram9_run0_eq : (box10544_15_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387)) = box10544_15_gram9_run0 := by decide +kernel

private theorem box10544_15_gram9_run : box10544_15_gram7_right.bind (run row10544Orientation.signs 2 0x72a8b387) = box10544_15_gram9_run0 :=
  box10544_15_gram9_run0_eq

private def box10544_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram9_run0 0 0 4 7 (-63725322198268) false).map Grid.toRows)
private def box10544_15_gram9_left : Option (Grid 12) := box10544_15_gram9_leftRows.map Grid.ofRows
private theorem box10544_15_gram9_left_eq : splitChild? row10544Orientation.signs box10544_15_gram9_run0 0 0 4 7 (-63725322198268) false = box10544_15_gram9_left := by decide +kernel

private def box10544_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram9_run0 0 0 4 7 (-63725322198268) true).map Grid.toRows)
private def box10544_15_gram9_right : Option (Grid 12) := box10544_15_gram9_rightRows.map Grid.ofRows
private theorem box10544_15_gram9_right_eq : splitChild? row10544Orientation.signs box10544_15_gram9_run0 0 0 4 7 (-63725322198268) true = box10544_15_gram9_right := by decide +kernel

private theorem box10544_15_gram10_run : box10544_15_gram9_left.bind (run row10544Orientation.signs 0 0x0) = box10544_15_gram9_left :=
  run_from_zero row10544Orientation.signs 0 box10544_15_gram9_left

private def box10544_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram9_left 0 0 7 8 (93534263312136) false).map Grid.toRows)
private def box10544_15_gram10_left : Option (Grid 12) := box10544_15_gram10_leftRows.map Grid.ofRows
private theorem box10544_15_gram10_left_eq : splitChild? row10544Orientation.signs box10544_15_gram9_left 0 0 7 8 (93534263312136) false = box10544_15_gram10_left := by decide +kernel

private def box10544_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram9_left 0 0 7 8 (93534263312136) true).map Grid.toRows)
private def box10544_15_gram10_right : Option (Grid 12) := box10544_15_gram10_rightRows.map Grid.ofRows
private theorem box10544_15_gram10_right_eq : splitChild? row10544Orientation.signs box10544_15_gram9_left 0 0 7 8 (93534263312136) true = box10544_15_gram10_right := by decide +kernel

private def box10544_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram10_left.bind (run row10544Orientation.signs 2 0xb3877083))).map Grid.toRows)
private def box10544_15_gram11_run0 : Option (Grid 12) := box10544_15_gram11_run0Rows.map Grid.ofRows
private theorem box10544_15_gram11_run0_eq : (box10544_15_gram10_left.bind (run row10544Orientation.signs 2 0xb3877083)) = box10544_15_gram11_run0 := by decide +kernel

private theorem box10544_15_gram11_run : box10544_15_gram10_left.bind (run row10544Orientation.signs 2 0xb3877083) = box10544_15_gram11_run0 :=
  box10544_15_gram11_run0_eq

private def box10544_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram11_run0 0 0 4 7 (-80649797320601) false).map Grid.toRows)
private def box10544_15_gram11_left : Option (Grid 12) := box10544_15_gram11_leftRows.map Grid.ofRows
private theorem box10544_15_gram11_left_eq : splitChild? row10544Orientation.signs box10544_15_gram11_run0 0 0 4 7 (-80649797320601) false = box10544_15_gram11_left := by decide +kernel

private def box10544_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram11_run0 0 0 4 7 (-80649797320601) true).map Grid.toRows)
private def box10544_15_gram11_right : Option (Grid 12) := box10544_15_gram11_rightRows.map Grid.ofRows
private theorem box10544_15_gram11_right_eq : splitChild? row10544Orientation.signs box10544_15_gram11_run0 0 0 4 7 (-80649797320601) true = box10544_15_gram11_right := by decide +kernel

private def box10544_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram11_left.bind (run row10544Orientation.signs 11 0x649886946498ba83927186b972a8b98764879784a874))).map Grid.toRows)
private def box10544_15_gram12_run0 : Option (Grid 12) := box10544_15_gram12_run0Rows.map Grid.ofRows
private theorem box10544_15_gram12_run0_eq : (box10544_15_gram11_left.bind (run row10544Orientation.signs 11 0x649886946498ba83927186b972a8b98764879784a874)) = box10544_15_gram12_run0 := by decide +kernel

private theorem box10544_15_gram12_run : box10544_15_gram11_left.bind (run row10544Orientation.signs 11 0x649886946498ba83927186b972a8b98764879784a874) = box10544_15_gram12_run0 :=
  box10544_15_gram12_run0_eq

private def box10544_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram12_run0 0 0 7 8 (83570866689595) false).map Grid.toRows)
private def box10544_15_gram12_left : Option (Grid 12) := box10544_15_gram12_leftRows.map Grid.ofRows
private theorem box10544_15_gram12_left_eq : splitChild? row10544Orientation.signs box10544_15_gram12_run0 0 0 7 8 (83570866689595) false = box10544_15_gram12_left := by decide +kernel

private def box10544_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram12_run0 0 0 7 8 (83570866689595) true).map Grid.toRows)
private def box10544_15_gram12_right : Option (Grid 12) := box10544_15_gram12_rightRows.map Grid.ofRows
private theorem box10544_15_gram12_right_eq : splitChild? row10544Orientation.signs box10544_15_gram12_run0 0 0 7 8 (83570866689595) true = box10544_15_gram12_right := by decide +kernel

private def box10544_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram12_left.bind (run row10544Orientation.signs 32 0x9084807390629231403121a032404310a08742b64296709660b493849084b04390629271a041403164b04310a1b7729660b4b183b07392714031b6a76497ba87a687b487b387438772969784a8747083))).map Grid.toRows)
private def box10544_15_gram13_run0 : Option (Grid 12) := box10544_15_gram13_run0Rows.map Grid.ofRows
private theorem box10544_15_gram13_run0_eq : (box10544_15_gram12_left.bind (run row10544Orientation.signs 32 0x9084807390629231403121a032404310a08742b64296709660b493849084b04390629271a041403164b04310a1b7729660b4b183b07392714031b6a76497ba87a687b487b387438772969784a8747083)) = box10544_15_gram13_run0 := by decide +kernel

private def box10544_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram13_run0.bind (run row10544Orientation.signs 8 0x9084807390629231403121a032404310))).map Grid.toRows)
private def box10544_15_gram13_run32 : Option (Grid 12) := box10544_15_gram13_run32Rows.map Grid.ofRows
private theorem box10544_15_gram13_run32_eq : (box10544_15_gram13_run0.bind (run row10544Orientation.signs 8 0x9084807390629231403121a032404310)) = box10544_15_gram13_run32 := by decide +kernel

private theorem box10544_15_gram13_run : box10544_15_gram12_left.bind (run row10544Orientation.signs 40 0x9084807390629231403121a032404310a08742b64296709660b493849084b04390629271a041403164b04310a1b7729660b4b183b07392714031b6a76497ba87a687b487b387438772969784a8747083) = box10544_15_gram13_run32 :=
  run_from_eq row10544Orientation.signs 32 8 0x9084807390629231403121a032404310a08742b64296709660b493849084b04390629271a041403164b04310a1b7729660b4b183b07392714031b6a76497ba87a687b487b387438772969784a8747083 box10544_15_gram13_run0_eq (box10544_15_gram13_run32_eq)

def box10544_15_gram13 : Tree 12 := .close 40 0x9084807390629231403121a032404310a08742b64296709660b493849084b04390629271a041403164b04310a1b7729660b4b183b07392714031b6a76497ba87a687b487b387438772969784a8747083
private theorem box10544_15_gram13_checked : box10544_15_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram13_run (by decide +kernel)

private def box10544_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram12_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694649886946498869464988694649886946498869464988694649886949271a041403172a86498a1b782b642b68694b1837183b07343916498b6a7ba87a6876487b387438797849184a87486748174))).map Grid.toRows)
private def box10544_15_gram14_run0 : Option (Grid 12) := box10544_15_gram14_run0Rows.map Grid.ofRows
private theorem box10544_15_gram14_run0_eq : (box10544_15_gram12_right.bind (run row10544Orientation.signs 32 0x649886946498869464988694649886946498869464988694649886946498869464988694649886949271a041403172a86498a1b782b642b68694b1837183b07343916498b6a7ba87a6876487b387438797849184a87486748174)) = box10544_15_gram14_run0 := by decide +kernel

private def box10544_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram14_run0.bind (run row10544Orientation.signs 13 0x6498869464988694649886946498869464988694649886946498))).map Grid.toRows)
private def box10544_15_gram14_run32 : Option (Grid 12) := box10544_15_gram14_run32Rows.map Grid.ofRows
private theorem box10544_15_gram14_run32_eq : (box10544_15_gram14_run0.bind (run row10544Orientation.signs 13 0x6498869464988694649886946498869464988694649886946498)) = box10544_15_gram14_run32 := by decide +kernel

private theorem box10544_15_gram14_run : box10544_15_gram12_right.bind (run row10544Orientation.signs 45 0x649886946498869464988694649886946498869464988694649886946498869464988694649886949271a041403172a86498a1b782b642b68694b1837183b07343916498b6a7ba87a6876487b387438797849184a87486748174) = box10544_15_gram14_run32 :=
  run_from_eq row10544Orientation.signs 32 13 0x649886946498869464988694649886946498869464988694649886946498869464988694649886949271a041403172a86498a1b782b642b68694b1837183b07343916498b6a7ba87a6876487b387438797849184a87486748174 box10544_15_gram14_run0_eq (box10544_15_gram14_run32_eq)

private def box10544_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram14_run32 0 0 4 7 (-89112034881768) false).map Grid.toRows)
private def box10544_15_gram14_left : Option (Grid 12) := box10544_15_gram14_leftRows.map Grid.ofRows
private theorem box10544_15_gram14_left_eq : splitChild? row10544Orientation.signs box10544_15_gram14_run32 0 0 4 7 (-89112034881768) false = box10544_15_gram14_left := by decide +kernel

private def box10544_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram14_run32 0 0 4 7 (-89112034881768) true).map Grid.toRows)
private def box10544_15_gram14_right : Option (Grid 12) := box10544_15_gram14_rightRows.map Grid.ofRows
private theorem box10544_15_gram14_right_eq : splitChild? row10544Orientation.signs box10544_15_gram14_run32 0 0 4 7 (-89112034881768) true = box10544_15_gram14_right := by decide +kernel

private def box10544_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram14_left.bind (run row10544Orientation.signs 24 0x6290926060b49084b04390629231403132a0324093a8a3b7b4874387a2964296a08691846084a974a874a67486748174))).map Grid.toRows)
private def box10544_15_gram15_run0 : Option (Grid 12) := box10544_15_gram15_run0Rows.map Grid.ofRows
private theorem box10544_15_gram15_run0_eq : (box10544_15_gram14_left.bind (run row10544Orientation.signs 24 0x6290926060b49084b04390629231403132a0324093a8a3b7b4874387a2964296a08691846084a974a874a67486748174)) = box10544_15_gram15_run0 := by decide +kernel

private theorem box10544_15_gram15_run : box10544_15_gram14_left.bind (run row10544Orientation.signs 24 0x6290926060b49084b04390629231403132a0324093a8a3b7b4874387a2964296a08691846084a974a874a67486748174) = box10544_15_gram15_run0 :=
  box10544_15_gram15_run0_eq

def box10544_15_gram15 : Tree 12 := .close 24 0x6290926060b49084b04390629231403132a0324093a8a3b7b4874387a2964296a08691846084a974a874a67486748174
private theorem box10544_15_gram15_checked : box10544_15_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram15_run (by decide +kernel)

private def box10544_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram14_right.bind (run row10544Orientation.signs 18 0x43104087709660b480949084b043906292714031b6a7ba87b4874387729697846084a874))).map Grid.toRows)
private def box10544_15_gram16_run0 : Option (Grid 12) := box10544_15_gram16_run0Rows.map Grid.ofRows
private theorem box10544_15_gram16_run0_eq : (box10544_15_gram14_right.bind (run row10544Orientation.signs 18 0x43104087709660b480949084b043906292714031b6a7ba87b4874387729697846084a874)) = box10544_15_gram16_run0 := by decide +kernel

private theorem box10544_15_gram16_run : box10544_15_gram14_right.bind (run row10544Orientation.signs 18 0x43104087709660b480949084b043906292714031b6a7ba87b4874387729697846084a874) = box10544_15_gram16_run0 :=
  box10544_15_gram16_run0_eq

def box10544_15_gram16 : Tree 12 := .close 18 0x43104087709660b480949084b043906292714031b6a7ba87b4874387729697846084a874
private theorem box10544_15_gram16_checked : box10544_15_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram16_run (by decide +kernel)

def box10544_15_gram14 : Tree 12 := .split 45 0x649886946498869464988694649886946498869464988694649886946498869464988694649886949271a041403172a86498a1b782b642b68694b1837183b07343916498b6a7ba87a6876487b387438797849184a87486748174 4 7 (-89112034881768) box10544_15_gram15 box10544_15_gram16
private theorem box10544_15_gram14_checked : box10544_15_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram14_run box10544_15_gram14_left_eq box10544_15_gram14_right_eq box10544_15_gram15_checked box10544_15_gram16_checked

def box10544_15_gram12 : Tree 12 := .split 11 0x649886946498ba83927186b972a8b98764879784a874 7 8 (83570866689595) box10544_15_gram13 box10544_15_gram14
private theorem box10544_15_gram12_checked : box10544_15_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_15_gram12_run box10544_15_gram12_left_eq box10544_15_gram12_right_eq box10544_15_gram13_checked box10544_15_gram14_checked

private def box10544_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram11_right.bind (run row10544Orientation.signs 30 0x9062923132402130421093849184908481748143403132404310421060b442a3b04340314310a3b7ba874387ba83403143b76497b487a3879784a874))).map Grid.toRows)
private def box10544_15_gram17_run0 : Option (Grid 12) := box10544_15_gram17_run0Rows.map Grid.ofRows
private theorem box10544_15_gram17_run0_eq : (box10544_15_gram11_right.bind (run row10544Orientation.signs 30 0x9062923132402130421093849184908481748143403132404310421060b442a3b04340314310a3b7ba874387ba83403143b76497b487a3879784a874)) = box10544_15_gram17_run0 := by decide +kernel

private theorem box10544_15_gram17_run : box10544_15_gram11_right.bind (run row10544Orientation.signs 30 0x9062923132402130421093849184908481748143403132404310421060b442a3b04340314310a3b7ba874387ba83403143b76497b487a3879784a874) = box10544_15_gram17_run0 :=
  box10544_15_gram17_run0_eq

def box10544_15_gram17 : Tree 12 := .close 30 0x9062923132402130421093849184908481748143403132404310421060b442a3b04340314310a3b7ba874387ba83403143b76497b487a3879784a874
private theorem box10544_15_gram17_checked : box10544_15_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram17_run (by decide +kernel)

def box10544_15_gram11 : Tree 12 := .split 2 0xb3877083 4 7 (-80649797320601) box10544_15_gram12 box10544_15_gram17
private theorem box10544_15_gram11_checked : box10544_15_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box10544_15_gram11_run box10544_15_gram11_left_eq box10544_15_gram11_right_eq box10544_15_gram12_checked box10544_15_gram17_checked

private def box10544_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram10_right.bind (run row10544Orientation.signs 25 0x649886946498869464988694649886946498869464988694649886946498ba6565a786946193b18375a8a6876487b3876387))).map Grid.toRows)
private def box10544_15_gram18_run0 : Option (Grid 12) := box10544_15_gram18_run0Rows.map Grid.ofRows
private theorem box10544_15_gram18_run0_eq : (box10544_15_gram10_right.bind (run row10544Orientation.signs 25 0x649886946498869464988694649886946498869464988694649886946498ba6565a786946193b18375a8a6876487b3876387)) = box10544_15_gram18_run0 := by decide +kernel

private theorem box10544_15_gram18_run : box10544_15_gram10_right.bind (run row10544Orientation.signs 25 0x649886946498869464988694649886946498869464988694649886946498ba6565a786946193b18375a8a6876487b3876387) = box10544_15_gram18_run0 :=
  box10544_15_gram18_run0_eq

private def box10544_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram18_run0 0 0 4 7 (-80649797320601) false).map Grid.toRows)
private def box10544_15_gram18_left : Option (Grid 12) := box10544_15_gram18_leftRows.map Grid.ofRows
private theorem box10544_15_gram18_left_eq : splitChild? row10544Orientation.signs box10544_15_gram18_run0 0 0 4 7 (-80649797320601) false = box10544_15_gram18_left := by decide +kernel

private def box10544_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram18_run0 0 0 4 7 (-80649797320601) true).map Grid.toRows)
private def box10544_15_gram18_right : Option (Grid 12) := box10544_15_gram18_rightRows.map Grid.ofRows
private theorem box10544_15_gram18_right_eq : splitChild? row10544Orientation.signs box10544_15_gram18_run0 0 0 4 7 (-80649797320601) true = box10544_15_gram18_right := by decide +kernel

private def box10544_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram18_left.bind (run row10544Orientation.signs 32 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a3906292717261903140316130431043b993b863b86498a3b7ba87b687b986a086869461846084a674a864b971403164988694a094a974a674718343919031649864874387978491848674b1748174))).map Grid.toRows)
private def box10544_15_gram19_run0 : Option (Grid 12) := box10544_15_gram19_run0Rows.map Grid.ofRows
private theorem box10544_15_gram19_run0_eq : (box10544_15_gram18_left.bind (run row10544Orientation.signs 32 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a3906292717261903140316130431043b993b863b86498a3b7ba87b687b986a086869461846084a674a864b971403164988694a094a974a674718343919031649864874387978491848674b1748174)) = box10544_15_gram19_run0 := by decide +kernel

private def box10544_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram19_run0.bind (run row10544Orientation.signs 25 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a39062927172619031403161304310))).map Grid.toRows)
private def box10544_15_gram19_run32 : Option (Grid 12) := box10544_15_gram19_run32Rows.map Grid.ofRows
private theorem box10544_15_gram19_run32_eq : (box10544_15_gram19_run0.bind (run row10544Orientation.signs 25 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a39062927172619031403161304310)) = box10544_15_gram19_run32 := by decide +kernel

private theorem box10544_15_gram19_run : box10544_15_gram18_left.bind (run row10544Orientation.signs 57 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a3906292717261903140316130431043b993b863b86498a3b7ba87b687b986a086869461846084a674a864b971403164988694a094a974a674718343919031649864874387978491848674b1748174) = box10544_15_gram19_run32 :=
  run_from_eq row10544Orientation.signs 32 25 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a3906292717261903140316130431043b993b863b86498a3b7ba87b687b986a086869461846084a674a864b971403164988694a094a974a674718343919031649864874387978491848674b1748174 box10544_15_gram19_run0_eq (box10544_15_gram19_run32_eq)

def box10544_15_gram19 : Tree 12 := .close 57 0x62919231216091306130213093106310321093a8a3b7ba87219661846084a964a86480a3906292717261903140316130431043b993b863b86498a3b7ba87b687b986a086869461846084a674a864b971403164988694a094a974a674718343919031649864874387978491848674b1748174
private theorem box10544_15_gram19_checked : box10544_15_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram19_run (by decide +kernel)

private def box10544_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram18_right.bind (run row10544Orientation.signs 4 0xa9749784b1748174))).map Grid.toRows)
private def box10544_15_gram20_run0 : Option (Grid 12) := box10544_15_gram20_run0Rows.map Grid.ofRows
private theorem box10544_15_gram20_run0_eq : (box10544_15_gram18_right.bind (run row10544Orientation.signs 4 0xa9749784b1748174)) = box10544_15_gram20_run0 := by decide +kernel

private theorem box10544_15_gram20_run : box10544_15_gram18_right.bind (run row10544Orientation.signs 4 0xa9749784b1748174) = box10544_15_gram20_run0 :=
  box10544_15_gram20_run0_eq

private def box10544_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram20_run0 0 0 7 8 (103497659934677) false).map Grid.toRows)
private def box10544_15_gram20_left : Option (Grid 12) := box10544_15_gram20_leftRows.map Grid.ofRows
private theorem box10544_15_gram20_left_eq : splitChild? row10544Orientation.signs box10544_15_gram20_run0 0 0 7 8 (103497659934677) false = box10544_15_gram20_left := by decide +kernel

private def box10544_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram20_run0 0 0 7 8 (103497659934677) true).map Grid.toRows)
private def box10544_15_gram20_right : Option (Grid 12) := box10544_15_gram20_rightRows.map Grid.ofRows
private theorem box10544_15_gram20_right_eq : splitChild? row10544Orientation.signs box10544_15_gram20_run0 0 0 7 8 (103497659934677) true = box10544_15_gram20_right := by decide +kernel

private def box10544_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram20_left.bind (run row10544Orientation.signs 32 0x20966094908490629231403164b03240431042106498b6a74296a6b560b4869493849184817471838143b0439271403164b0431072a8b6a74387ba74b073403143b7a687b487b3877083))).map Grid.toRows)
private def box10544_15_gram21_run0 : Option (Grid 12) := box10544_15_gram21_run0Rows.map Grid.ofRows
private theorem box10544_15_gram21_run0_eq : (box10544_15_gram20_left.bind (run row10544Orientation.signs 32 0x20966094908490629231403164b03240431042106498b6a74296a6b560b4869493849184817471838143b0439271403164b0431072a8b6a74387ba74b073403143b7a687b487b3877083)) = box10544_15_gram21_run0 := by decide +kernel

private def box10544_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram21_run0.bind (run row10544Orientation.signs 5 0x20966094908490629231))).map Grid.toRows)
private def box10544_15_gram21_run32 : Option (Grid 12) := box10544_15_gram21_run32Rows.map Grid.ofRows
private theorem box10544_15_gram21_run32_eq : (box10544_15_gram21_run0.bind (run row10544Orientation.signs 5 0x20966094908490629231)) = box10544_15_gram21_run32 := by decide +kernel

private theorem box10544_15_gram21_run : box10544_15_gram20_left.bind (run row10544Orientation.signs 37 0x20966094908490629231403164b03240431042106498b6a74296a6b560b4869493849184817471838143b0439271403164b0431072a8b6a74387ba74b073403143b7a687b487b3877083) = box10544_15_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 5 0x20966094908490629231403164b03240431042106498b6a74296a6b560b4869493849184817471838143b0439271403164b0431072a8b6a74387ba74b073403143b7a687b487b3877083 box10544_15_gram21_run0_eq (box10544_15_gram21_run32_eq)

def box10544_15_gram21 : Tree 12 := .close 37 0x20966094908490629231403164b03240431042106498b6a74296a6b560b4869493849184817471838143b0439271403164b0431072a8b6a74387ba74b073403143b7a687b487b3877083
private theorem box10544_15_gram21_checked : box10544_15_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram21_run (by decide +kernel)

private def box10544_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram20_right.bind (run row10544Orientation.signs 32 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b64296b986a6b5b26561b4a89486946084ba74b974a974a174a19371839271403175a872a86498a3b743b765a7ba87a687b4876487b38763879784867481747183))).map Grid.toRows)
private def box10544_15_gram22_run0 : Option (Grid 12) := box10544_15_gram22_run0Rows.map Grid.ofRows
private theorem box10544_15_gram22_run0_eq : (box10544_15_gram20_right.bind (run row10544Orientation.signs 32 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b64296b986a6b5b26561b4a89486946084ba74b974a974a174a19371839271403175a872a86498a3b743b765a7ba87a687b4876487b38763879784867481747183)) = box10544_15_gram22_run0 := by decide +kernel

private def box10544_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram22_run0.bind (run row10544Orientation.signs 32 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b6))).map Grid.toRows)
private def box10544_15_gram22_run32 : Option (Grid 12) := box10544_15_gram22_run32Rows.map Grid.ofRows
private theorem box10544_15_gram22_run32_eq : (box10544_15_gram22_run0.bind (run row10544Orientation.signs 32 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b6)) = box10544_15_gram22_run32 := by decide +kernel

private def box10544_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram22_run32.bind (run row10544Orientation.signs 6 0x908440b39062b04242b19271))).map Grid.toRows)
private def box10544_15_gram22_run64 : Option (Grid 12) := box10544_15_gram22_run64Rows.map Grid.ofRows
private theorem box10544_15_gram22_run64_eq : (box10544_15_gram22_run32.bind (run row10544Orientation.signs 6 0x908440b39062b04242b19271)) = box10544_15_gram22_run64 := by decide +kernel

private theorem box10544_15_gram22_run : box10544_15_gram20_right.bind (run row10544Orientation.signs 70 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b64296b986a6b5b26561b4a89486946084ba74b974a974a174a19371839271403175a872a86498a3b743b765a7ba87a687b4876487b38763879784867481747183) = box10544_15_gram22_run64 :=
  run_from_eq row10544Orientation.signs 32 38 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b64296b986a6b5b26561b4a89486946084ba74b974a974a174a19371839271403175a872a86498a3b743b765a7ba87a687b4876487b38763879784867481747183 box10544_15_gram22_run0_eq (run_from_eq row10544Orientation.signs 32 6 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b6 box10544_15_gram22_run32_eq (box10544_15_gram22_run64_eq))

def box10544_15_gram22 : Tree 12 := .close 70 0x908440b39062b04242b192717261403142a0613021304310321043b9b4984296b986a286b26563b421b486946174b1938273b943b0439271a04140313240431093b872a86498b6a765a742b64296b986a6b5b26561b4a89486946084ba74b974a974a174a19371839271403175a872a86498a3b743b765a7ba87a687b4876487b38763879784867481747183
private theorem box10544_15_gram22_checked : box10544_15_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram22_run (by decide +kernel)

def box10544_15_gram20 : Tree 12 := .split 4 0xa9749784b1748174 7 8 (103497659934677) box10544_15_gram21 box10544_15_gram22
private theorem box10544_15_gram20_checked : box10544_15_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram20_run box10544_15_gram20_left_eq box10544_15_gram20_right_eq box10544_15_gram21_checked box10544_15_gram22_checked

def box10544_15_gram18 : Tree 12 := .split 25 0x649886946498869464988694649886946498869464988694649886946498ba6565a786946193b18375a8a6876487b3876387 4 7 (-80649797320601) box10544_15_gram19 box10544_15_gram20
private theorem box10544_15_gram18_checked : box10544_15_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram18_run box10544_15_gram18_left_eq box10544_15_gram18_right_eq box10544_15_gram19_checked box10544_15_gram20_checked

def box10544_15_gram10 : Tree 12 := .split 0 0x0 7 8 (93534263312136) box10544_15_gram11 box10544_15_gram18
private theorem box10544_15_gram10_checked : box10544_15_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box10544_15_gram10_run box10544_15_gram10_left_eq box10544_15_gram10_right_eq box10544_15_gram11_checked box10544_15_gram18_checked

private def box10544_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram9_right.bind (run row10544Orientation.signs 32 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b94343914031324021304310421086b99184b94381434391b97140313240431042109184b183814343914031431091848143439140314310918481434391403143b742a7978491848174))).map Grid.toRows)
private def box10544_15_gram23_run0 : Option (Grid 12) := box10544_15_gram23_run0Rows.map Grid.ofRows
private theorem box10544_15_gram23_run0_eq : (box10544_15_gram9_right.bind (run row10544Orientation.signs 32 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b94343914031324021304310421086b99184b94381434391b97140313240431042109184b183814343914031431091848143439140314310918481434391403143b742a7978491848174)) = box10544_15_gram23_run0 := by decide +kernel

private def box10544_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram23_run0.bind (run row10544Orientation.signs 32 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b9434391403132402130))).map Grid.toRows)
private def box10544_15_gram23_run32 : Option (Grid 12) := box10544_15_gram23_run32Rows.map Grid.ofRows
private theorem box10544_15_gram23_run32_eq : (box10544_15_gram23_run0.bind (run row10544Orientation.signs 32 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b9434391403132402130)) = box10544_15_gram23_run32 := by decide +kernel

private def box10544_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram23_run32.bind (run row10544Orientation.signs 13 0x90629231903132903240913021309310421060b4938491849084))).map Grid.toRows)
private def box10544_15_gram23_run64 : Option (Grid 12) := box10544_15_gram23_run64Rows.map Grid.ofRows
private theorem box10544_15_gram23_run64_eq : (box10544_15_gram23_run32.bind (run row10544Orientation.signs 13 0x90629231903132903240913021309310421060b4938491849084)) = box10544_15_gram23_run64 := by decide +kernel

private theorem box10544_15_gram23_run : box10544_15_gram9_right.bind (run row10544Orientation.signs 77 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b94343914031324021304310421086b99184b94381434391b97140313240431042109184b183814343914031431091848143439140314310918481434391403143b742a7978491848174) = box10544_15_gram23_run64 :=
  run_from_eq row10544Orientation.signs 32 45 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b94343914031324021304310421086b99184b94381434391b97140313240431042109184b183814343914031431091848143439140314310918481434391403143b742a7978491848174 box10544_15_gram23_run0_eq (run_from_eq row10544Orientation.signs 32 13 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b9434391403132402130 box10544_15_gram23_run32_eq (box10544_15_gram23_run64_eq))

def box10544_15_gram23 : Tree 12 := .close 77 0x90629231903132903240913021309310421060b493849184908481747183814390624391923140313240213043104210649860b493849184b0738143b0434031324021304310421086b964987084b073b94343914031324021304310421086b99184b94381434391b97140313240431042109184b183814343914031431091848143439140314310918481434391403143b742a7978491848174
private theorem box10544_15_gram23_checked : box10544_15_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram23_run (by decide +kernel)

def box10544_15_gram9 : Tree 12 := .split 2 0x72a8b387 4 7 (-63725322198268) box10544_15_gram10 box10544_15_gram23
private theorem box10544_15_gram9_checked : box10544_15_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram9_run box10544_15_gram9_left_eq box10544_15_gram9_right_eq box10544_15_gram10_checked box10544_15_gram23_checked

def box10544_15_gram7 : Tree 12 := .split 0 0x0 7 8 (73607470067055) box10544_15_gram8 box10544_15_gram9
private theorem box10544_15_gram7_checked : box10544_15_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram7_run box10544_15_gram7_left_eq box10544_15_gram7_right_eq box10544_15_gram8_checked box10544_15_gram9_checked

def box10544_15_gram1 : Tree 12 := .split 4 0x8143431040314310 4 7 (-97574272442934) box10544_15_gram2 box10544_15_gram7
theorem box10544_15_gram1_checked : box10544_15_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_15_gram1_run box10544_15_gram1_left_eq box10544_15_gram1_right_eq box10544_15_gram2_checked box10544_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
