module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram48_left.bind (run row27658Orientation.signs 10 0x7320321021303210425121303210217032707310))).map Grid.toRows)
private def box27658_1_gram49_run0 : Option (Grid 12) := box27658_1_gram49_run0Rows.map Grid.ofRows
private theorem box27658_1_gram49_run0_eq : (box27658_1_gram48_left.bind (run row27658Orientation.signs 10 0x7320321021303210425121303210217032707310)) = box27658_1_gram49_run0 := by decide +kernel

private theorem box27658_1_gram49_run : box27658_1_gram48_left.bind (run row27658Orientation.signs 10 0x7320321021303210425121303210217032707310) = box27658_1_gram49_run0 :=
  box27658_1_gram49_run0_eq

private def box27658_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram49_run0 0 0 1 7 (-81775185513550) false).map Grid.toRows)
private def box27658_1_gram49_left : Option (Grid 12) := box27658_1_gram49_leftRows.map Grid.ofRows
private theorem box27658_1_gram49_left_eq : splitChild? row27658Orientation.signs box27658_1_gram49_run0 0 0 1 7 (-81775185513550) false = box27658_1_gram49_left := by decide +kernel

private def box27658_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram49_run0 0 0 1 7 (-81775185513550) true).map Grid.toRows)
private def box27658_1_gram49_right : Option (Grid 12) := box27658_1_gram49_rightRows.map Grid.ofRows
private theorem box27658_1_gram49_right_eq : splitChild? row27658Orientation.signs box27658_1_gram49_run0 0 0 1 7 (-81775185513550) true = box27658_1_gram49_right := by decide +kernel

private def box27658_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram49_left.bind (run row27658Orientation.signs 5 0x32107653547140712170))).map Grid.toRows)
private def box27658_1_gram50_run0 : Option (Grid 12) := box27658_1_gram50_run0Rows.map Grid.ofRows
private theorem box27658_1_gram50_run0_eq : (box27658_1_gram49_left.bind (run row27658Orientation.signs 5 0x32107653547140712170)) = box27658_1_gram50_run0 := by decide +kernel

private theorem box27658_1_gram50_run : box27658_1_gram49_left.bind (run row27658Orientation.signs 5 0x32107653547140712170) = box27658_1_gram50_run0 :=
  box27658_1_gram50_run0_eq

private def box27658_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram50_run0 0 0 0 7 (74007615705495) false).map Grid.toRows)
private def box27658_1_gram50_left : Option (Grid 12) := box27658_1_gram50_leftRows.map Grid.ofRows
private theorem box27658_1_gram50_left_eq : splitChild? row27658Orientation.signs box27658_1_gram50_run0 0 0 0 7 (74007615705495) false = box27658_1_gram50_left := by decide +kernel

private def box27658_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram50_run0 0 0 0 7 (74007615705495) true).map Grid.toRows)
private def box27658_1_gram50_right : Option (Grid 12) := box27658_1_gram50_rightRows.map Grid.ofRows
private theorem box27658_1_gram50_right_eq : splitChild? row27658Orientation.signs box27658_1_gram50_run0 0 0 0 7 (74007615705495) true = box27658_1_gram50_right := by decide +kernel

private def box27658_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram50_left.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b281527142715321b690b2908470927082704270b1709170b7409740b540954021307320612032106097b094b0845074b0838073763282714071502132702170974073207310))).map Grid.toRows)
private def box27658_1_gram51_run0 : Option (Grid 12) := box27658_1_gram51_run0Rows.map Grid.ofRows
private theorem box27658_1_gram51_run0_eq : (box27658_1_gram50_left.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b281527142715321b690b2908470927082704270b1709170b7409740b540954021307320612032106097b094b0845074b0838073763282714071502132702170974073207310)) = box27658_1_gram51_run0 := by decide +kernel

private def box27658_1_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram51_run0.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b28152714271))).map Grid.toRows)
private def box27658_1_gram51_run32 : Option (Grid 12) := box27658_1_gram51_run32Rows.map Grid.ofRows
private theorem box27658_1_gram51_run32_eq : (box27658_1_gram51_run0.bind (run row27658Orientation.signs 32 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b28152714271)) = box27658_1_gram51_run32 := by decide +kernel

private theorem box27658_1_gram51_run : box27658_1_gram50_left.bind (run row27658Orientation.signs 64 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b281527142715321b690b2908470927082704270b1709170b7409740b540954021307320612032106097b094b0845074b0838073763282714071502132702170974073207310) = box27658_1_gram51_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b281527142715321b690b2908470927082704270b1709170b7409740b540954021307320612032106097b094b0845074b0838073763282714071502132702170974073207310 box27658_1_gram51_run0_eq (box27658_1_gram51_run32_eq)

def box27658_1_gram51 : Tree 12 := .close 64 0x52b885b7b587b5a6b796b296b6a58573827392537632653252719541b621b5215321713021307320321065bab296b284b1848273925381326132b281527142715321b690b2908470927082704270b1709170b7409740b540954021307320612032106097b094b0845074b0838073763282714071502132702170974073207310
private theorem box27658_1_gram51_checked : box27658_1_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram51_run (by decide +kernel)

private def box27658_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram50_right.bind (run row27658Orientation.signs 23 0xb690609797409540405176325071b290b1403210b0845074b0838073769280714071502192703270217097407310))).map Grid.toRows)
private def box27658_1_gram52_run0 : Option (Grid 12) := box27658_1_gram52_run0Rows.map Grid.ofRows
private theorem box27658_1_gram52_run0_eq : (box27658_1_gram50_right.bind (run row27658Orientation.signs 23 0xb690609797409540405176325071b290b1403210b0845074b0838073769280714071502192703270217097407310)) = box27658_1_gram52_run0 := by decide +kernel

private theorem box27658_1_gram52_run : box27658_1_gram50_right.bind (run row27658Orientation.signs 23 0xb690609797409540405176325071b290b1403210b0845074b0838073769280714071502192703270217097407310) = box27658_1_gram52_run0 :=
  box27658_1_gram52_run0_eq

private def box27658_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram52_run0 0 0 1 7 (-92957594060868) false).map Grid.toRows)
private def box27658_1_gram52_left : Option (Grid 12) := box27658_1_gram52_leftRows.map Grid.ofRows
private theorem box27658_1_gram52_left_eq : splitChild? row27658Orientation.signs box27658_1_gram52_run0 0 0 1 7 (-92957594060868) false = box27658_1_gram52_left := by decide +kernel

private def box27658_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram52_run0 0 0 1 7 (-92957594060868) true).map Grid.toRows)
private def box27658_1_gram52_right : Option (Grid 12) := box27658_1_gram52_rightRows.map Grid.ofRows
private theorem box27658_1_gram52_right_eq : splitChild? row27658Orientation.signs box27658_1_gram52_run0 0 0 1 7 (-92957594060868) true = box27658_1_gram52_right := by decide +kernel

private def box27658_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram52_left.bind (run row27658Orientation.signs 32 0x7152526165bab587b5a6b796b6a561528541b6219740b54065bab296b284b184b0849253763265326132b281425140515321b690847092708270b170b540954032106197b0848073857154718271527180715071917021707310))).map Grid.toRows)
private def box27658_1_gram53_run0 : Option (Grid 12) := box27658_1_gram53_run0Rows.map Grid.ofRows
private theorem box27658_1_gram53_run0_eq : (box27658_1_gram52_left.bind (run row27658Orientation.signs 32 0x7152526165bab587b5a6b796b6a561528541b6219740b54065bab296b284b184b0849253763265326132b281425140515321b690847092708270b170b540954032106197b0848073857154718271527180715071917021707310)) = box27658_1_gram53_run0 := by decide +kernel

private def box27658_1_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram53_run0.bind (run row27658Orientation.signs 13 0x7152526165bab587b5a6b796b6a561528541b6219740b54065ba))).map Grid.toRows)
private def box27658_1_gram53_run32 : Option (Grid 12) := box27658_1_gram53_run32Rows.map Grid.ofRows
private theorem box27658_1_gram53_run32_eq : (box27658_1_gram53_run0.bind (run row27658Orientation.signs 13 0x7152526165bab587b5a6b796b6a561528541b6219740b54065ba)) = box27658_1_gram53_run32 := by decide +kernel

private theorem box27658_1_gram53_run : box27658_1_gram52_left.bind (run row27658Orientation.signs 45 0x7152526165bab587b5a6b796b6a561528541b6219740b54065bab296b284b184b0849253763265326132b281425140515321b690847092708270b170b540954032106197b0848073857154718271527180715071917021707310) = box27658_1_gram53_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x7152526165bab587b5a6b796b6a561528541b6219740b54065bab296b284b184b0849253763265326132b281425140515321b690847092708270b170b540954032106197b0848073857154718271527180715071917021707310 box27658_1_gram53_run0_eq (box27658_1_gram53_run32_eq)

def box27658_1_gram53 : Tree 12 := .close 45 0x7152526165bab587b5a6b796b6a561528541b6219740b54065bab296b284b184b0849253763265326132b281425140515321b690847092708270b170b540954032106197b0848073857154718271527180715071917021707310
private theorem box27658_1_gram53_checked : box27658_1_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram53_run (by decide +kernel)

private def box27658_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram52_right.bind (run row27658Orientation.signs 32 0x536252715321213065ba32b8b397b587b387b796b2969253763285715271b62153218270b170b74097409540213032106197b296b284b084807392537632b281547182715271427150714071532150213270917021707310))).map Grid.toRows)
private def box27658_1_gram54_run0 : Option (Grid 12) := box27658_1_gram54_run0Rows.map Grid.ofRows
private theorem box27658_1_gram54_run0_eq : (box27658_1_gram52_right.bind (run row27658Orientation.signs 32 0x536252715321213065ba32b8b397b587b387b796b2969253763285715271b62153218270b170b74097409540213032106197b296b284b084807392537632b281547182715271427150714071532150213270917021707310)) = box27658_1_gram54_run0 := by decide +kernel

private def box27658_1_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram54_run0.bind (run row27658Orientation.signs 12 0x536252715321213065ba32b8b397b587b387b796b2969253))).map Grid.toRows)
private def box27658_1_gram54_run32 : Option (Grid 12) := box27658_1_gram54_run32Rows.map Grid.ofRows
private theorem box27658_1_gram54_run32_eq : (box27658_1_gram54_run0.bind (run row27658Orientation.signs 12 0x536252715321213065ba32b8b397b587b387b796b2969253)) = box27658_1_gram54_run32 := by decide +kernel

private theorem box27658_1_gram54_run : box27658_1_gram52_right.bind (run row27658Orientation.signs 44 0x536252715321213065ba32b8b397b587b387b796b2969253763285715271b62153218270b170b74097409540213032106197b296b284b084807392537632b281547182715271427150714071532150213270917021707310) = box27658_1_gram54_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x536252715321213065ba32b8b397b587b387b796b2969253763285715271b62153218270b170b74097409540213032106197b296b284b084807392537632b281547182715271427150714071532150213270917021707310 box27658_1_gram54_run0_eq (box27658_1_gram54_run32_eq)

def box27658_1_gram54 : Tree 12 := .close 44 0x536252715321213065ba32b8b397b587b387b796b2969253763285715271b62153218270b170b74097409540213032106197b296b284b084807392537632b281547182715271427150714071532150213270917021707310
private theorem box27658_1_gram54_checked : box27658_1_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram54_run (by decide +kernel)

def box27658_1_gram52 : Tree 12 := .split 23 0xb690609797409540405176325071b290b1403210b0845074b0838073769280714071502192703270217097407310 1 7 (-92957594060868) box27658_1_gram53 box27658_1_gram54
private theorem box27658_1_gram52_checked : box27658_1_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram50_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram52_run box27658_1_gram52_left_eq box27658_1_gram52_right_eq box27658_1_gram53_checked box27658_1_gram54_checked

def box27658_1_gram50 : Tree 12 := .split 5 0x32107653547140712170 0 7 (74007615705495) box27658_1_gram51 box27658_1_gram52
private theorem box27658_1_gram50_checked : box27658_1_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram50_run box27658_1_gram50_left_eq box27658_1_gram50_right_eq box27658_1_gram51_checked box27658_1_gram52_checked

private def box27658_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram49_right.bind (run row27658Orientation.signs 32 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b2818271427142514051954153215021b690b290b1709170984097402130732032105087b084b0838073765360536532503285715471407153215021327021707310))).map Grid.toRows)
private def box27658_1_gram55_run0 : Option (Grid 12) := box27658_1_gram55_run0Rows.map Grid.ofRows
private theorem box27658_1_gram55_run0_eq : (box27658_1_gram49_right.bind (run row27658Orientation.signs 32 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b2818271427142514051954153215021b690b290b1709170984097402130732032105087b084b0838073765360536532503285715471407153215021327021707310)) = box27658_1_gram55_run0 := by decide +kernel

private def box27658_1_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram55_run0.bind (run row27658Orientation.signs 32 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b281))).map Grid.toRows)
private def box27658_1_gram55_run32 : Option (Grid 12) := box27658_1_gram55_run32Rows.map Grid.ofRows
private theorem box27658_1_gram55_run32_eq : (box27658_1_gram55_run0.bind (run row27658Orientation.signs 32 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b281)) = box27658_1_gram55_run32 := by decide +kernel

private def box27658_1_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram55_run32.bind (run row27658Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27658_1_gram55_run64 : Option (Grid 12) := box27658_1_gram55_run64Rows.map Grid.ofRows
private theorem box27658_1_gram55_run64_eq : (box27658_1_gram55_run32.bind (run row27658Orientation.signs 1 0x8162)) = box27658_1_gram55_run64 := by decide +kernel

private theorem box27658_1_gram55_run : box27658_1_gram49_right.bind (run row27658Orientation.signs 65 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b2818271427142514051954153215021b690b290b1709170984097402130732032105087b084b0838073765360536532503285715471407153215021327021707310) = box27658_1_gram55_run64 :=
  run_from_eq row27658Orientation.signs 32 33 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b2818271427142514051954153215021b690b290b1709170984097402130732032105087b084b0838073765360536532503285715471407153215021327021707310 box27658_1_gram55_run0_eq (run_from_eq row27658Orientation.signs 32 1 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b281 box27658_1_gram55_run32_eq (box27658_1_gram55_run64_eq))

def box27658_1_gram55 : Tree 12 := .close 65 0x8162615281326132827165ba86b9b587b7967632853281328271b6215321b17061709840974021307320321061976097b296b284b08492838073925376328132b2818271427142514051954153215021b690b290b1709170984097402130732032105087b084b0838073765360536532503285715471407153215021327021707310
private theorem box27658_1_gram55_checked : box27658_1_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram55_run (by decide +kernel)

def box27658_1_gram49 : Tree 12 := .split 10 0x7320321021303210425121303210217032707310 1 7 (-81775185513550) box27658_1_gram50 box27658_1_gram55
theorem box27658_1_gram49_checked : box27658_1_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram49_run box27658_1_gram49_left_eq box27658_1_gram49_right_eq box27658_1_gram50_checked box27658_1_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
