module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram62_right.bind (run row27658Orientation.signs 7 0x2130321021305471327097307310))).map Grid.toRows)
private def box27658_3_gram84_run0 : Option (Grid 12) := box27658_3_gram84_run0Rows.map Grid.ofRows
private theorem box27658_3_gram84_run0_eq : (box27658_3_gram62_right.bind (run row27658Orientation.signs 7 0x2130321021305471327097307310)) = box27658_3_gram84_run0 := by decide +kernel

private theorem box27658_3_gram84_run : box27658_3_gram62_right.bind (run row27658Orientation.signs 7 0x2130321021305471327097307310) = box27658_3_gram84_run0 :=
  box27658_3_gram84_run0_eq

private def box27658_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram84_run0 0 0 0 7 (99269610860842) false).map Grid.toRows)
private def box27658_3_gram84_left : Option (Grid 12) := box27658_3_gram84_leftRows.map Grid.ofRows
private theorem box27658_3_gram84_left_eq : splitChild? row27658Orientation.signs box27658_3_gram84_run0 0 0 0 7 (99269610860842) false = box27658_3_gram84_left := by decide +kernel

private def box27658_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram84_run0 0 0 0 7 (99269610860842) true).map Grid.toRows)
private def box27658_3_gram84_right : Option (Grid 12) := box27658_3_gram84_rightRows.map Grid.ofRows
private theorem box27658_3_gram84_right_eq : splitChild? row27658Orientation.signs box27658_3_gram84_run0 0 0 0 7 (99269610860842) true = box27658_3_gram84_right := by decide +kernel

private def box27658_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram84_left.bind (run row27658Orientation.signs 32 0x6197b296b6219270b170917097409540b296b08461324051b69061976097b2847632b28150719231b29092704270b170917097403210b0845074b0838073765382714071425153215021327021707310))).map Grid.toRows)
private def box27658_3_gram85_run0 : Option (Grid 12) := box27658_3_gram85_run0Rows.map Grid.ofRows
private theorem box27658_3_gram85_run0_eq : (box27658_3_gram84_left.bind (run row27658Orientation.signs 32 0x6197b296b6219270b170917097409540b296b08461324051b69061976097b2847632b28150719231b29092704270b170917097403210b0845074b0838073765382714071425153215021327021707310)) = box27658_3_gram85_run0 := by decide +kernel

private def box27658_3_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram85_run0.bind (run row27658Orientation.signs 8 0x6197b296b6219270b170917097409540))).map Grid.toRows)
private def box27658_3_gram85_run32 : Option (Grid 12) := box27658_3_gram85_run32Rows.map Grid.ofRows
private theorem box27658_3_gram85_run32_eq : (box27658_3_gram85_run0.bind (run row27658Orientation.signs 8 0x6197b296b6219270b170917097409540)) = box27658_3_gram85_run32 := by decide +kernel

private theorem box27658_3_gram85_run : box27658_3_gram84_left.bind (run row27658Orientation.signs 40 0x6197b296b6219270b170917097409540b296b08461324051b69061976097b2847632b28150719231b29092704270b170917097403210b0845074b0838073765382714071425153215021327021707310) = box27658_3_gram85_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x6197b296b6219270b170917097409540b296b08461324051b69061976097b2847632b28150719231b29092704270b170917097403210b0845074b0838073765382714071425153215021327021707310 box27658_3_gram85_run0_eq (box27658_3_gram85_run32_eq)

private def box27658_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram85_run32 0 0 1 7 (-71213371748117) false).map Grid.toRows)
private def box27658_3_gram85_left : Option (Grid 12) := box27658_3_gram85_leftRows.map Grid.ofRows
private theorem box27658_3_gram85_left_eq : splitChild? row27658Orientation.signs box27658_3_gram85_run32 0 0 1 7 (-71213371748117) false = box27658_3_gram85_left := by decide +kernel

private def box27658_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram85_run32 0 0 1 7 (-71213371748117) true).map Grid.toRows)
private def box27658_3_gram85_right : Option (Grid 12) := box27658_3_gram85_rightRows.map Grid.ofRows
private theorem box27658_3_gram85_right_eq : splitChild? row27658Orientation.signs box27658_3_gram85_run32 0 0 1 7 (-71213371748117) true = box27658_3_gram85_right := by decide +kernel

private def box27658_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram85_left.bind (run row27658Orientation.signs 32 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b184925376326532813285718271b62153219270b17091709740954032106197b296b284b084807392538132547182715271427150714071b62176215321b170917021707310))).map Grid.toRows)
private def box27658_3_gram86_run0 : Option (Grid 12) := box27658_3_gram86_run0Rows.map Grid.ofRows
private theorem box27658_3_gram86_run0_eq : (box27658_3_gram85_left.bind (run row27658Orientation.signs 32 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b184925376326532813285718271b62153219270b17091709740954032106197b296b284b084807392538132547182715271427150714071b62176215321b170917021707310)) = box27658_3_gram86_run0 := by decide +kernel

private def box27658_3_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram86_run0.bind (run row27658Orientation.signs 22 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b18492537632))).map Grid.toRows)
private def box27658_3_gram86_run32 : Option (Grid 12) := box27658_3_gram86_run32Rows.map Grid.ofRows
private theorem box27658_3_gram86_run32_eq : (box27658_3_gram86_run0.bind (run row27658Orientation.signs 22 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b18492537632)) = box27658_3_gram86_run32 := by decide +kernel

private theorem box27658_3_gram86_run : box27658_3_gram85_left.bind (run row27658Orientation.signs 54 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b184925376326532813285718271b62153219270b17091709740954032106197b296b284b084807392538132547182715271427150714071b62176215321b170917021707310) = box27658_3_gram86_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b184925376326532813285718271b62153219270b17091709740954032106197b296b284b084807392538132547182715271427150714071b62176215321b170917021707310 box27658_3_gram86_run0_eq (box27658_3_gram86_run32_eq)

def box27658_3_gram86 : Tree 12 := .close 54 0xb25121bab5a6b296a2659265a165b284b182615281328271b62165ba6197b587b796b296b284b184925376326532813285718271b62153219270b17091709740954032106197b296b284b084807392538132547182715271427150714071b62176215321b170917021707310
private theorem box27658_3_gram86_checked : box27658_3_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram85_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram86_run (by decide +kernel)

private def box27658_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram85_right.bind (run row27658Orientation.signs 17 0x21b8b296928381328271b621b1709840b284b0848073813261328271327021707310))).map Grid.toRows)
private def box27658_3_gram87_run0 : Option (Grid 12) := box27658_3_gram87_run0Rows.map Grid.ofRows
private theorem box27658_3_gram87_run0_eq : (box27658_3_gram85_right.bind (run row27658Orientation.signs 17 0x21b8b296928381328271b621b1709840b284b0848073813261328271327021707310)) = box27658_3_gram87_run0 := by decide +kernel

private theorem box27658_3_gram87_run : box27658_3_gram85_right.bind (run row27658Orientation.signs 17 0x21b8b296928381328271b621b1709840b284b0848073813261328271327021707310) = box27658_3_gram87_run0 :=
  box27658_3_gram87_run0_eq

def box27658_3_gram87 : Tree 12 := .close 17 0x21b8b296928381328271b621b1709840b284b0848073813261328271327021707310
private theorem box27658_3_gram87_checked : box27658_3_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram85_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram87_run (by decide +kernel)

def box27658_3_gram85 : Tree 12 := .split 40 0x6197b296b6219270b170917097409540b296b08461324051b69061976097b2847632b28150719231b29092704270b170917097403210b0845074b0838073765382714071425153215021327021707310 1 7 (-71213371748117) box27658_3_gram86 box27658_3_gram87
private theorem box27658_3_gram85_checked : box27658_3_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram84_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram85_run box27658_3_gram85_left_eq box27658_3_gram85_right_eq box27658_3_gram86_checked box27658_3_gram87_checked

private def box27658_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram84_right.bind (run row27658Orientation.signs 17 0xb281b2909270b1709740b084b0838073765361328271807140714251327021707310))).map Grid.toRows)
private def box27658_3_gram88_run0 : Option (Grid 12) := box27658_3_gram88_run0Rows.map Grid.ofRows
private theorem box27658_3_gram88_run0_eq : (box27658_3_gram84_right.bind (run row27658Orientation.signs 17 0xb281b2909270b1709740b084b0838073765361328271807140714251327021707310)) = box27658_3_gram88_run0 := by decide +kernel

private theorem box27658_3_gram88_run : box27658_3_gram84_right.bind (run row27658Orientation.signs 17 0xb281b2909270b1709740b084b0838073765361328271807140714251327021707310) = box27658_3_gram88_run0 :=
  box27658_3_gram88_run0_eq

private def box27658_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram88_run0 0 0 1 7 (-71213371748117) false).map Grid.toRows)
private def box27658_3_gram88_left : Option (Grid 12) := box27658_3_gram88_leftRows.map Grid.ofRows
private theorem box27658_3_gram88_left_eq : splitChild? row27658Orientation.signs box27658_3_gram88_run0 0 0 1 7 (-71213371748117) false = box27658_3_gram88_left := by decide +kernel

private def box27658_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram88_run0 0 0 1 7 (-71213371748117) true).map Grid.toRows)
private def box27658_3_gram88_right : Option (Grid 12) := box27658_3_gram88_rightRows.map Grid.ofRows
private theorem box27658_3_gram88_right_eq : splitChild? row27658Orientation.signs box27658_3_gram88_run0 0 0 1 7 (-71213371748117) true = box27658_3_gram88_right := by decide +kernel

private def box27658_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram88_left.bind (run row27658Orientation.signs 15 0xb3844350b540b08450748073615265325471807150714071532132707310))).map Grid.toRows)
private def box27658_3_gram89_run0 : Option (Grid 12) := box27658_3_gram89_run0Rows.map Grid.ofRows
private theorem box27658_3_gram89_run0_eq : (box27658_3_gram88_left.bind (run row27658Orientation.signs 15 0xb3844350b540b08450748073615265325471807150714071532132707310)) = box27658_3_gram89_run0 := by decide +kernel

private theorem box27658_3_gram89_run : box27658_3_gram88_left.bind (run row27658Orientation.signs 15 0xb3844350b540b08450748073615265325471807150714071532132707310) = box27658_3_gram89_run0 :=
  box27658_3_gram89_run0_eq

private def box27658_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram89_run0 0 0 0 7 (105158278411142) false).map Grid.toRows)
private def box27658_3_gram89_left : Option (Grid 12) := box27658_3_gram89_leftRows.map Grid.ofRows
private theorem box27658_3_gram89_left_eq : splitChild? row27658Orientation.signs box27658_3_gram89_run0 0 0 0 7 (105158278411142) false = box27658_3_gram89_left := by decide +kernel

private def box27658_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram89_run0 0 0 0 7 (105158278411142) true).map Grid.toRows)
private def box27658_3_gram89_right : Option (Grid 12) := box27658_3_gram89_rightRows.map Grid.ofRows
private theorem box27658_3_gram89_right_eq : splitChild? row27658Orientation.signs box27658_3_gram89_run0 0 0 0 7 (105158278411142) true = box27658_3_gram89_right := by decide +kernel

private def box27658_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram89_left.bind (run row27658Orientation.signs 31 0x32b8b397b387b796b2969253b6215321827097409540b296b284b184b673807376328132613282715271427150714071923142703270b1702170b7407310))).map Grid.toRows)
private def box27658_3_gram90_run0 : Option (Grid 12) := box27658_3_gram90_run0Rows.map Grid.ofRows
private theorem box27658_3_gram90_run0_eq : (box27658_3_gram89_left.bind (run row27658Orientation.signs 31 0x32b8b397b387b796b2969253b6215321827097409540b296b284b184b673807376328132613282715271427150714071923142703270b1702170b7407310)) = box27658_3_gram90_run0 := by decide +kernel

private theorem box27658_3_gram90_run : box27658_3_gram89_left.bind (run row27658Orientation.signs 31 0x32b8b397b387b796b2969253b6215321827097409540b296b284b184b673807376328132613282715271427150714071923142703270b1702170b7407310) = box27658_3_gram90_run0 :=
  box27658_3_gram90_run0_eq

def box27658_3_gram90 : Tree 12 := .close 31 0x32b8b397b387b796b2969253b6215321827097409540b296b284b184b673807376328132613282715271427150714071923142703270b1702170b7407310
private theorem box27658_3_gram90_checked : box27658_3_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram90_run (by decide +kernel)

private def box27658_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram89_right.bind (run row27658Orientation.signs 32 0x52b8b587b5a6b796b296b6a5925365328571b621532182709740b540954065bab296b284b184b084b6738073763281326132827152714271807150713270b1702170b7407310))).map Grid.toRows)
private def box27658_3_gram91_run0 : Option (Grid 12) := box27658_3_gram91_run0Rows.map Grid.ofRows
private theorem box27658_3_gram91_run0_eq : (box27658_3_gram89_right.bind (run row27658Orientation.signs 32 0x52b8b587b5a6b796b296b6a5925365328571b621532182709740b540954065bab296b284b184b084b6738073763281326132827152714271807150713270b1702170b7407310)) = box27658_3_gram91_run0 := by decide +kernel

private def box27658_3_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram91_run0.bind (run row27658Orientation.signs 3 0x52b8b587b5a6))).map Grid.toRows)
private def box27658_3_gram91_run32 : Option (Grid 12) := box27658_3_gram91_run32Rows.map Grid.ofRows
private theorem box27658_3_gram91_run32_eq : (box27658_3_gram91_run0.bind (run row27658Orientation.signs 3 0x52b8b587b5a6)) = box27658_3_gram91_run32 := by decide +kernel

private theorem box27658_3_gram91_run : box27658_3_gram89_right.bind (run row27658Orientation.signs 35 0x52b8b587b5a6b796b296b6a5925365328571b621532182709740b540954065bab296b284b184b084b6738073763281326132827152714271807150713270b1702170b7407310) = box27658_3_gram91_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x52b8b587b5a6b796b296b6a5925365328571b621532182709740b540954065bab296b284b184b084b6738073763281326132827152714271807150713270b1702170b7407310 box27658_3_gram91_run0_eq (box27658_3_gram91_run32_eq)

def box27658_3_gram91 : Tree 12 := .close 35 0x52b8b587b5a6b796b296b6a5925365328571b621532182709740b540954065bab296b284b184b084b6738073763281326132827152714271807150713270b1702170b7407310
private theorem box27658_3_gram91_checked : box27658_3_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram91_run (by decide +kernel)

def box27658_3_gram89 : Tree 12 := .split 15 0xb3844350b540b08450748073615265325471807150714071532132707310 0 7 (105158278411142) box27658_3_gram90 box27658_3_gram91
private theorem box27658_3_gram89_checked : box27658_3_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram89_run box27658_3_gram89_left_eq box27658_3_gram89_right_eq box27658_3_gram90_checked box27658_3_gram91_checked

private def box27658_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram88_right.bind (run row27658Orientation.signs 32 0x81626152813265ba86b9b587b79685718271b6218621762186b96197b296b284b1849174925376328132613282715321b6909270b17098409740954032106197b084807360737632507140717621327021707310))).map Grid.toRows)
private def box27658_3_gram92_run0 : Option (Grid 12) := box27658_3_gram92_run0Rows.map Grid.ofRows
private theorem box27658_3_gram92_run0_eq : (box27658_3_gram88_right.bind (run row27658Orientation.signs 32 0x81626152813265ba86b9b587b79685718271b6218621762186b96197b296b284b1849174925376328132613282715321b6909270b17098409740954032106197b084807360737632507140717621327021707310)) = box27658_3_gram92_run0 := by decide +kernel

private def box27658_3_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram92_run0.bind (run row27658Orientation.signs 10 0x81626152813265ba86b9b587b79685718271b621))).map Grid.toRows)
private def box27658_3_gram92_run32 : Option (Grid 12) := box27658_3_gram92_run32Rows.map Grid.ofRows
private theorem box27658_3_gram92_run32_eq : (box27658_3_gram92_run0.bind (run row27658Orientation.signs 10 0x81626152813265ba86b9b587b79685718271b621)) = box27658_3_gram92_run32 := by decide +kernel

private theorem box27658_3_gram92_run : box27658_3_gram88_right.bind (run row27658Orientation.signs 42 0x81626152813265ba86b9b587b79685718271b6218621762186b96197b296b284b1849174925376328132613282715321b6909270b17098409740954032106197b084807360737632507140717621327021707310) = box27658_3_gram92_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x81626152813265ba86b9b587b79685718271b6218621762186b96197b296b284b1849174925376328132613282715321b6909270b17098409740954032106197b084807360737632507140717621327021707310 box27658_3_gram92_run0_eq (box27658_3_gram92_run32_eq)

def box27658_3_gram92 : Tree 12 := .close 42 0x81626152813265ba86b9b587b79685718271b6218621762186b96197b296b284b1849174925376328132613282715321b6909270b17098409740954032106197b084807360737632507140717621327021707310
private theorem box27658_3_gram92_checked : box27658_3_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram92_run (by decide +kernel)

def box27658_3_gram88 : Tree 12 := .split 17 0xb281b2909270b1709740b084b0838073765361328271807140714251327021707310 1 7 (-71213371748117) box27658_3_gram89 box27658_3_gram92
private theorem box27658_3_gram88_checked : box27658_3_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram84_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram88_run box27658_3_gram88_left_eq box27658_3_gram88_right_eq box27658_3_gram89_checked box27658_3_gram92_checked

def box27658_3_gram84 : Tree 12 := .split 7 0x2130321021305471327097307310 0 7 (99269610860842) box27658_3_gram85 box27658_3_gram88
theorem box27658_3_gram84_checked : box27658_3_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram84_run box27658_3_gram84_left_eq box27658_3_gram84_right_eq box27658_3_gram85_checked box27658_3_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
