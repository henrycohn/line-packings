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
private def box27768_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram53_right.bind (run row27768Orientation.signs 21 0x637273217320709497537532732070949753732070949753753273a1a321a271a2514251405153215210))).map Grid.toRows)
private def box27768_14_gram61_run0 : Option (Grid 12) := box27768_14_gram61_run0Rows.map Grid.ofRows
private theorem box27768_14_gram61_run0_eq : (box27768_14_gram53_right.bind (run row27768Orientation.signs 21 0x637273217320709497537532732070949753732070949753753273a1a321a271a2514251405153215210)) = box27768_14_gram61_run0 := by decide +kernel

private theorem box27768_14_gram61_run : box27768_14_gram53_right.bind (run row27768Orientation.signs 21 0x637273217320709497537532732070949753732070949753753273a1a321a271a2514251405153215210) = box27768_14_gram61_run0 :=
  box27768_14_gram61_run0_eq

private def box27768_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram61_run0 0 0 0 5 (99852253038856) false).map Grid.toRows)
private def box27768_14_gram61_left : Option (Grid 12) := box27768_14_gram61_leftRows.map Grid.ofRows
private theorem box27768_14_gram61_left_eq : splitChild? row27768Orientation.signs box27768_14_gram61_run0 0 0 0 5 (99852253038856) false = box27768_14_gram61_left := by decide +kernel

private def box27768_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram61_run0 0 0 0 5 (99852253038856) true).map Grid.toRows)
private def box27768_14_gram61_right : Option (Grid 12) := box27768_14_gram61_rightRows.map Grid.ofRows
private theorem box27768_14_gram61_right_eq : splitChild? row27768Orientation.signs box27768_14_gram61_run0 0 0 0 5 (99852253038856) true = box27768_14_gram61_right := by decide +kernel

private def box27768_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram61_left.bind (run row27768Orientation.signs 15 0x9053873282a1a27171949154975395409053753240515321915095405210))).map Grid.toRows)
private def box27768_14_gram62_run0 : Option (Grid 12) := box27768_14_gram62_run0Rows.map Grid.ofRows
private theorem box27768_14_gram62_run0_eq : (box27768_14_gram61_left.bind (run row27768Orientation.signs 15 0x9053873282a1a27171949154975395409053753240515321915095405210)) = box27768_14_gram62_run0 := by decide +kernel

private theorem box27768_14_gram62_run : box27768_14_gram61_left.bind (run row27768Orientation.signs 15 0x9053873282a1a27171949154975395409053753240515321915095405210) = box27768_14_gram62_run0 :=
  box27768_14_gram62_run0_eq

private def box27768_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram62_run0 0 0 0 5 (89266644414989) false).map Grid.toRows)
private def box27768_14_gram62_left : Option (Grid 12) := box27768_14_gram62_leftRows.map Grid.ofRows
private theorem box27768_14_gram62_left_eq : splitChild? row27768Orientation.signs box27768_14_gram62_run0 0 0 0 5 (89266644414989) false = box27768_14_gram62_left := by decide +kernel

private def box27768_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram62_run0 0 0 0 5 (89266644414989) true).map Grid.toRows)
private def box27768_14_gram62_right : Option (Grid 12) := box27768_14_gram62_rightRows.map Grid.ofRows
private theorem box27768_14_gram62_right_eq : splitChild? row27768Orientation.signs box27768_14_gram62_run0 0 0 0 5 (89266644414989) true = box27768_14_gram62_right := by decide +kernel

private def box27768_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram62_left.bind (run row27768Orientation.signs 32 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053b062a95276427532b03287a1a271732196506450635043509150964095407194b264915497539253905360526042753240514231a02143509150954053105210))).map Grid.toRows)
private def box27768_14_gram63_run0 : Option (Grid 12) := box27768_14_gram63_run0Rows.map Grid.ofRows
private theorem box27768_14_gram63_run0_eq : (box27768_14_gram62_left.bind (run row27768Orientation.signs 32 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053b062a95276427532b03287a1a271732196506450635043509150964095407194b264915497539253905360526042753240514231a02143509150954053105210)) = box27768_14_gram63_run0 := by decide +kernel

private def box27768_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram63_run0.bind (run row27768Orientation.signs 32 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053))).map Grid.toRows)
private def box27768_14_gram63_run32 : Option (Grid 12) := box27768_14_gram63_run32Rows.map Grid.ofRows
private theorem box27768_14_gram63_run32_eq : (box27768_14_gram63_run0.bind (run row27768Orientation.signs 32 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053)) = box27768_14_gram63_run32 := by decide +kernel

private def box27768_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram63_run32.bind (run row27768Orientation.signs 8 0xb4828472843282b1b2814251b4902150))).map Grid.toRows)
private def box27768_14_gram63_run64 : Option (Grid 12) := box27768_14_gram63_run64Rows.map Grid.ofRows
private theorem box27768_14_gram63_run64_eq : (box27768_14_gram63_run32.bind (run row27768Orientation.signs 8 0xb4828472843282b1b2814251b4902150)) = box27768_14_gram63_run64 := by decide +kernel

private theorem box27768_14_gram63_run : box27768_14_gram62_left.bind (run row27768Orientation.signs 72 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053b062a95276427532b03287a1a271732196506450635043509150964095407194b264915497539253905360526042753240514231a02143509150954053105210) = box27768_14_gram63_run64 :=
  run_from_eq row27768Orientation.signs 32 40 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053b062a95276427532b03287a1a271732196506450635043509150964095407194b264915497539253905360526042753240514231a02143509150954053105210 box27768_14_gram63_run0_eq (run_from_eq row27768Orientation.signs 32 8 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053 box27768_14_gram63_run32_eq (box27768_14_gram63_run64_eq))

def box27768_14_gram63 : Tree 12 := .close 72 0xb4828472843282b1b2814251b4902150b140b0a882b652b6a095ba65b265b065a054b593b193b2838273a653b342803287a1a3217321b490954082b6b496b296a4757194915486738273975392539053b062a95276427532b03287a1a271732196506450635043509150964095407194b264915497539253905360526042753240514231a02143509150954053105210
private theorem box27768_14_gram63_checked : box27768_14_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram63_run (by decide +kernel)

private def box27768_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram62_right.bind (run row27768Orientation.signs 32 0x52b6b593b2838273b342732182b6b496b296867387a1965064506350435096409540732071947094b264915497539253905360527642604242514051423143509150954053105210))).map Grid.toRows)
private def box27768_14_gram64_run0 : Option (Grid 12) := box27768_14_gram64_run0Rows.map Grid.ofRows
private theorem box27768_14_gram64_run0_eq : (box27768_14_gram62_right.bind (run row27768Orientation.signs 32 0x52b6b593b2838273b342732182b6b496b296867387a1965064506350435096409540732071947094b264915497539253905360527642604242514051423143509150954053105210)) = box27768_14_gram64_run0 := by decide +kernel

private def box27768_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram64_run0.bind (run row27768Orientation.signs 4 0x52b6b593b2838273))).map Grid.toRows)
private def box27768_14_gram64_run32 : Option (Grid 12) := box27768_14_gram64_run32Rows.map Grid.ofRows
private theorem box27768_14_gram64_run32_eq : (box27768_14_gram64_run0.bind (run row27768Orientation.signs 4 0x52b6b593b2838273)) = box27768_14_gram64_run32 := by decide +kernel

private theorem box27768_14_gram64_run : box27768_14_gram62_right.bind (run row27768Orientation.signs 36 0x52b6b593b2838273b342732182b6b496b296867387a1965064506350435096409540732071947094b264915497539253905360527642604242514051423143509150954053105210) = box27768_14_gram64_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0x52b6b593b2838273b342732182b6b496b296867387a1965064506350435096409540732071947094b264915497539253905360527642604242514051423143509150954053105210 box27768_14_gram64_run0_eq (box27768_14_gram64_run32_eq)

def box27768_14_gram64 : Tree 12 := .close 36 0x52b6b593b2838273b342732182b6b496b296867387a1965064506350435096409540732071947094b264915497539253905360527642604242514051423143509150954053105210
private theorem box27768_14_gram64_checked : box27768_14_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram64_run (by decide +kernel)

def box27768_14_gram62 : Tree 12 := .split 15 0x9053873282a1a27171949154975395409053753240515321915095405210 0 5 (89266644414989) box27768_14_gram63 box27768_14_gram64
private theorem box27768_14_gram62_checked : box27768_14_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram62_run box27768_14_gram62_left_eq box27768_14_gram62_right_eq box27768_14_gram63_checked box27768_14_gram64_checked

private def box27768_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram61_right.bind (run row27768Orientation.signs 5 0xa321a251425140515210))).map Grid.toRows)
private def box27768_14_gram65_run0 : Option (Grid 12) := box27768_14_gram65_run0Rows.map Grid.ofRows
private theorem box27768_14_gram65_run0_eq : (box27768_14_gram61_right.bind (run row27768Orientation.signs 5 0xa321a251425140515210)) = box27768_14_gram65_run0 := by decide +kernel

private theorem box27768_14_gram65_run : box27768_14_gram61_right.bind (run row27768Orientation.signs 5 0xa321a251425140515210) = box27768_14_gram65_run0 :=
  box27768_14_gram65_run0_eq

private def box27768_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram65_run0 0 0 0 5 (110437861662723) false).map Grid.toRows)
private def box27768_14_gram65_left : Option (Grid 12) := box27768_14_gram65_leftRows.map Grid.ofRows
private theorem box27768_14_gram65_left_eq : splitChild? row27768Orientation.signs box27768_14_gram65_run0 0 0 0 5 (110437861662723) false = box27768_14_gram65_left := by decide +kernel

private def box27768_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram65_run0 0 0 0 5 (110437861662723) true).map Grid.toRows)
private def box27768_14_gram65_right : Option (Grid 12) := box27768_14_gram65_rightRows.map Grid.ofRows
private theorem box27768_14_gram65_right_eq : splitChild? row27768Orientation.signs box27768_14_gram65_run0 0 0 0 5 (110437861662723) true = box27768_14_gram65_right := by decide +kernel

private def box27768_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram65_left.bind (run row27768Orientation.signs 29 0x63b9b3a8ba65b593b342b49096509540b496b296a65392539053b062b03296506450635096409540905363526052604240514231435053105210))).map Grid.toRows)
private def box27768_14_gram66_run0 : Option (Grid 12) := box27768_14_gram66_run0Rows.map Grid.ofRows
private theorem box27768_14_gram66_run0_eq : (box27768_14_gram65_left.bind (run row27768Orientation.signs 29 0x63b9b3a8ba65b593b342b49096509540b496b296a65392539053b062b03296506450635096409540905363526052604240514231435053105210)) = box27768_14_gram66_run0 := by decide +kernel

private theorem box27768_14_gram66_run : box27768_14_gram65_left.bind (run row27768Orientation.signs 29 0x63b9b3a8ba65b593b342b49096509540b496b296a65392539053b062b03296506450635096409540905363526052604240514231435053105210) = box27768_14_gram66_run0 :=
  box27768_14_gram66_run0_eq

def box27768_14_gram66 : Tree 12 := .close 29 0x63b9b3a8ba65b593b342b49096509540b496b296a65392539053b062b03296506450635096409540905363526052604240514231435053105210
private theorem box27768_14_gram66_checked : box27768_14_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram66_run (by decide +kernel)

private def box27768_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram65_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a6217321965096409540b496b29684a571a5a475a175a65392539053a321965064506350435096409540905363526152605260427532a25142514051954053105210))).map Grid.toRows)
private def box27768_14_gram67_run0 : Option (Grid 12) := box27768_14_gram67_run0Rows.map Grid.ofRows
private theorem box27768_14_gram67_run0_eq : (box27768_14_gram65_right.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a6217321965096409540b496b29684a571a5a475a175a65392539053a321965064506350435096409540905363526152605260427532a25142514051954053105210)) = box27768_14_gram67_run0 := by decide +kernel

private def box27768_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram67_run0.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a621))).map Grid.toRows)
private def box27768_14_gram67_run32 : Option (Grid 12) := box27768_14_gram67_run32Rows.map Grid.ofRows
private theorem box27768_14_gram67_run32_eq : (box27768_14_gram67_run0.bind (run row27768Orientation.signs 32 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a621)) = box27768_14_gram67_run32 := by decide +kernel

private def box27768_14_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram67_run32.bind (run row27768Orientation.signs 2 0x32b8b3a8))).map Grid.toRows)
private def box27768_14_gram67_run64 : Option (Grid 12) := box27768_14_gram67_run64Rows.map Grid.ofRows
private theorem box27768_14_gram67_run64_eq : (box27768_14_gram67_run32.bind (run row27768Orientation.signs 2 0x32b8b3a8)) = box27768_14_gram67_run64 := by decide +kernel

private theorem box27768_14_gram67_run : box27768_14_gram65_right.bind (run row27768Orientation.signs 66 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a6217321965096409540b496b29684a571a5a475a175a65392539053a321965064506350435096409540905363526152605260427532a25142514051954053105210) = box27768_14_gram67_run64 :=
  run_from_eq row27768Orientation.signs 32 34 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a6217321965096409540b496b29684a571a5a475a175a65392539053a321965064506350435096409540905363526152605260427532a25142514051954053105210 box27768_14_gram67_run0_eq (run_from_eq row27768Orientation.signs 32 2 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a621 box27768_14_gram67_run32_eq (box27768_14_gram67_run64_eq))

def box27768_14_gram67 : Tree 12 := .close 66 0x32b8b3a882b6ba65b265b593b283b34282a1a251a321b490a6408640b29684a5a475a175a065b08385739253b492b062b34275328432803287a175a182a18271a251a6217321965096409540b496b29684a571a5a475a175a65392539053a321965064506350435096409540905363526152605260427532a25142514051954053105210
private theorem box27768_14_gram67_checked : box27768_14_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram67_run (by decide +kernel)

def box27768_14_gram65 : Tree 12 := .split 5 0xa321a251425140515210 0 5 (110437861662723) box27768_14_gram66 box27768_14_gram67
private theorem box27768_14_gram65_checked : box27768_14_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram65_run box27768_14_gram65_left_eq box27768_14_gram65_right_eq box27768_14_gram66_checked box27768_14_gram67_checked

def box27768_14_gram61 : Tree 12 := .split 21 0x637273217320709497537532732070949753732070949753753273a1a321a271a2514251405153215210 0 5 (99852253038856) box27768_14_gram62 box27768_14_gram65
theorem box27768_14_gram61_checked : box27768_14_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram61_run box27768_14_gram61_left_eq box27768_14_gram61_right_eq box27768_14_gram62_checked box27768_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
