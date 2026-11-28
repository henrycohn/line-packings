module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

/-! # Gram checks for row 27516 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_2_gram1_run : box27516_2_gram0_left.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram0_left :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram0_left

private def box27516_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram0_left 0 0 1 9 (96070183234717) false).map Grid.toRows)
private def box27516_2_gram1_left : Option (Grid 12) := box27516_2_gram1_leftRows.map Grid.ofRows
private theorem box27516_2_gram1_left_eq : splitChild? row27516Orientation.signs box27516_2_gram0_left 0 0 1 9 (96070183234717) false = box27516_2_gram1_left := by decide +kernel

private def box27516_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram0_left 0 0 1 9 (96070183234717) true).map Grid.toRows)
private def box27516_2_gram1_right : Option (Grid 12) := box27516_2_gram1_rightRows.map Grid.ofRows
private theorem box27516_2_gram1_right_eq : splitChild? row27516Orientation.signs box27516_2_gram0_left 0 0 1 9 (96070183234717) true = box27516_2_gram1_right := by decide +kernel

private def box27516_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram1_left.bind (run row27516Orientation.signs 2 0x71946091))).map Grid.toRows)
private def box27516_2_gram2_run0 : Option (Grid 12) := box27516_2_gram2_run0Rows.map Grid.ofRows
private theorem box27516_2_gram2_run0_eq : (box27516_2_gram1_left.bind (run row27516Orientation.signs 2 0x71946091)) = box27516_2_gram2_run0 := by decide +kernel

private theorem box27516_2_gram2_run : box27516_2_gram1_left.bind (run row27516Orientation.signs 2 0x71946091) = box27516_2_gram2_run0 :=
  box27516_2_gram2_run0_eq

private def box27516_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram2_run0 0 0 5 9 (-146211142092257) false).map Grid.toRows)
private def box27516_2_gram2_left : Option (Grid 12) := box27516_2_gram2_leftRows.map Grid.ofRows
private theorem box27516_2_gram2_left_eq : splitChild? row27516Orientation.signs box27516_2_gram2_run0 0 0 5 9 (-146211142092257) false = box27516_2_gram2_left := by decide +kernel

private def box27516_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram2_run0 0 0 5 9 (-146211142092257) true).map Grid.toRows)
private def box27516_2_gram2_right : Option (Grid 12) := box27516_2_gram2_rightRows.map Grid.ofRows
private theorem box27516_2_gram2_right_eq : splitChild? row27516Orientation.signs box27516_2_gram2_run0 0 0 5 9 (-146211142092257) true = box27516_2_gram2_right := by decide +kernel

private def box27516_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram2_left.bind (run row27516Orientation.signs 32 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341951075a873a8a39891a58593a9838741504171909510a3988193a9837062769154915041a3988594639460949184965484935493a9834031a39843957594a953))).map Grid.toRows)
private def box27516_2_gram3_run0 : Option (Grid 12) := box27516_2_gram3_run0Rows.map Grid.ofRows
private theorem box27516_2_gram3_run0_eq : (box27516_2_gram2_left.bind (run row27516Orientation.signs 32 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341951075a873a8a39891a58593a9838741504171909510a3988193a9837062769154915041a3988594639460949184965484935493a9834031a39843957594a953)) = box27516_2_gram3_run0 := by decide +kernel

private def box27516_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram3_run0.bind (run row27516Orientation.signs 28 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341))).map Grid.toRows)
private def box27516_2_gram3_run32 : Option (Grid 12) := box27516_2_gram3_run32Rows.map Grid.ofRows
private theorem box27516_2_gram3_run32_eq : (box27516_2_gram3_run0.bind (run row27516Orientation.signs 28 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341)) = box27516_2_gram3_run32 := by decide +kernel

private theorem box27516_2_gram3_run : box27516_2_gram2_left.bind (run row27516Orientation.signs 60 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341951075a873a8a39891a58593a9838741504171909510a3988193a9837062769154915041a3988594639460949184965484935493a9834031a39843957594a953) = box27516_2_gram3_run32 :=
  run_from_eq row27516Orientation.signs 32 28 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341951075a873a8a39891a58593a9838741504171909510a3988193a9837062769154915041a3988594639460949184965484935493a9834031a39843957594a953 box27516_2_gram3_run0_eq (box27516_2_gram3_run32_eq)

def box27516_2_gram3 : Tree 12 := .close 60 0x759497649654765475a365b954b9a39895b6b49696b56574735465b375a3a98376535491a39891a563949654735465b375a3a98354917341951075a873a8a39891a58593a9838741504171909510a3988193a9837062769154915041a3988594639460949184965484935493a9834031a39843957594a953
private theorem box27516_2_gram3_checked : box27516_2_gram3.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram3_run (by decide +kernel)

private theorem box27516_2_gram4_run : box27516_2_gram2_right.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram2_right :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram2_right

private def box27516_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram2_right 0 0 1 9 (71147668147712) false).map Grid.toRows)
private def box27516_2_gram4_left : Option (Grid 12) := box27516_2_gram4_leftRows.map Grid.ofRows
private theorem box27516_2_gram4_left_eq : splitChild? row27516Orientation.signs box27516_2_gram2_right 0 0 1 9 (71147668147712) false = box27516_2_gram4_left := by decide +kernel

private def box27516_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram2_right 0 0 1 9 (71147668147712) true).map Grid.toRows)
private def box27516_2_gram4_right : Option (Grid 12) := box27516_2_gram4_rightRows.map Grid.ofRows
private theorem box27516_2_gram4_right_eq : splitChild? row27516Orientation.signs box27516_2_gram2_right 0 0 1 9 (71147668147712) true = box27516_2_gram4_right := by decide +kernel

private def box27516_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram4_left.bind (run row27516Orientation.signs 32 0x5041547075a885a787a5756370627691549185615361506187417341862160217190219092708270974092306120321073a86394609465b381937062869176914391809187419641719021606120639481947194609491848493706276914391409196419041))).map Grid.toRows)
private def box27516_2_gram5_run0 : Option (Grid 12) := box27516_2_gram5_run0Rows.map Grid.ofRows
private theorem box27516_2_gram5_run0_eq : (box27516_2_gram4_left.bind (run row27516Orientation.signs 32 0x5041547075a885a787a5756370627691549185615361506187417341862160217190219092708270974092306120321073a86394609465b381937062869176914391809187419641719021606120639481947194609491848493706276914391409196419041)) = box27516_2_gram5_run0 := by decide +kernel

private def box27516_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram5_run0.bind (run row27516Orientation.signs 19 0x5041547075a885a787a575637062769154918561536150618741734186216021719021909270))).map Grid.toRows)
private def box27516_2_gram5_run32 : Option (Grid 12) := box27516_2_gram5_run32Rows.map Grid.ofRows
private theorem box27516_2_gram5_run32_eq : (box27516_2_gram5_run0.bind (run row27516Orientation.signs 19 0x5041547075a885a787a575637062769154918561536150618741734186216021719021909270)) = box27516_2_gram5_run32 := by decide +kernel

private theorem box27516_2_gram5_run : box27516_2_gram4_left.bind (run row27516Orientation.signs 51 0x5041547075a885a787a5756370627691549185615361506187417341862160217190219092708270974092306120321073a86394609465b381937062869176914391809187419641719021606120639481947194609491848493706276914391409196419041) = box27516_2_gram5_run32 :=
  run_from_eq row27516Orientation.signs 32 19 0x5041547075a885a787a5756370627691549185615361506187417341862160217190219092708270974092306120321073a86394609465b381937062869176914391809187419641719021606120639481947194609491848493706276914391409196419041 box27516_2_gram5_run0_eq (box27516_2_gram5_run32_eq)

def box27516_2_gram5 : Tree 12 := .close 51 0x5041547075a885a787a5756370627691549185615361506187417341862160217190219092708270974092306120321073a86394609465b381937062869176914391809187419641719021606120639481947194609491848493706276914391409196419041
private theorem box27516_2_gram5_checked : box27516_2_gram5.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram5_run (by decide +kernel)

private def box27516_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram4_right.bind (run row27516Orientation.signs 17 0x73a870627691874171907062769171907062769160948193a0834391809196419031))).map Grid.toRows)
private def box27516_2_gram6_run0 : Option (Grid 12) := box27516_2_gram6_run0Rows.map Grid.ofRows
private theorem box27516_2_gram6_run0_eq : (box27516_2_gram4_right.bind (run row27516Orientation.signs 17 0x73a870627691874171907062769171907062769160948193a0834391809196419031)) = box27516_2_gram6_run0 := by decide +kernel

private theorem box27516_2_gram6_run : box27516_2_gram4_right.bind (run row27516Orientation.signs 17 0x73a870627691874171907062769171907062769160948193a0834391809196419031) = box27516_2_gram6_run0 :=
  box27516_2_gram6_run0_eq

private def box27516_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram6_run0 0 0 5 9 (-124717253824374) false).map Grid.toRows)
private def box27516_2_gram6_left : Option (Grid 12) := box27516_2_gram6_leftRows.map Grid.ofRows
private theorem box27516_2_gram6_left_eq : splitChild? row27516Orientation.signs box27516_2_gram6_run0 0 0 5 9 (-124717253824374) false = box27516_2_gram6_left := by decide +kernel

private def box27516_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram6_run0 0 0 5 9 (-124717253824374) true).map Grid.toRows)
private def box27516_2_gram6_right : Option (Grid 12) := box27516_2_gram6_rightRows.map Grid.ofRows
private theorem box27516_2_gram6_right_eq : splitChild? row27516Orientation.signs box27516_2_gram6_run0 0 0 5 9 (-124717253824374) true = box27516_2_gram6_right := by decide +kernel

private def box27516_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a983a398a970a05454915091))).map Grid.toRows)
private def box27516_2_gram7_run0 : Option (Grid 12) := box27516_2_gram7_run0Rows.map Grid.ofRows
private theorem box27516_2_gram7_run0_eq : (box27516_2_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a983a398a970a05454915091)) = box27516_2_gram7_run0 := by decide +kernel

private theorem box27516_2_gram7_run : box27516_2_gram6_left.bind (run row27516Orientation.signs 11 0xa398a983a398a983a398a983a398a970a05454915091) = box27516_2_gram7_run0 :=
  box27516_2_gram7_run0_eq

private def box27516_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram7_run0 0 0 1 9 (83608925691214) false).map Grid.toRows)
private def box27516_2_gram7_left : Option (Grid 12) := box27516_2_gram7_leftRows.map Grid.ofRows
private theorem box27516_2_gram7_left_eq : splitChild? row27516Orientation.signs box27516_2_gram7_run0 0 0 1 9 (83608925691214) false = box27516_2_gram7_left := by decide +kernel

private def box27516_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram7_run0 0 0 1 9 (83608925691214) true).map Grid.toRows)
private def box27516_2_gram7_right : Option (Grid 12) := box27516_2_gram7_rightRows.map Grid.ofRows
private theorem box27516_2_gram7_right_eq : splitChild? row27516Orientation.signs box27516_2_gram7_run0 0 0 1 9 (83608925691214) true = box27516_2_gram7_right := by decide +kernel

private def box27516_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram7_left.bind (run row27516Orientation.signs 32 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3a983a07370627691874196414031a4907190a970216061205210a39863946094b7648193a983a083a073b4537062769143918091509140919641734190317190))).map Grid.toRows)
private def box27516_2_gram8_run0 : Option (Grid 12) := box27516_2_gram8_run0Rows.map Grid.ofRows
private theorem box27516_2_gram8_run0_eq : (box27516_2_gram7_left.bind (run row27516Orientation.signs 32 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3a983a07370627691874196414031a4907190a970216061205210a39863946094b7648193a983a083a073b4537062769143918091509140919641734190317190)) = box27516_2_gram8_run0 := by decide +kernel

private def box27516_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram8_run0.bind (run row27516Orientation.signs 30 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3))).map Grid.toRows)
private def box27516_2_gram8_run32 : Option (Grid 12) := box27516_2_gram8_run32Rows.map Grid.ofRows
private theorem box27516_2_gram8_run32_eq : (box27516_2_gram8_run0.bind (run row27516Orientation.signs 30 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3)) = box27516_2_gram8_run32 := by decide +kernel

private theorem box27516_2_gram8_run : box27516_2_gram7_left.bind (run row27516Orientation.signs 62 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3a983a07370627691874196414031a4907190a970216061205210a39863946094b7648193a983a083a073b4537062769143918091509140919641734190317190) = box27516_2_gram8_run32 :=
  run_from_eq row27516Orientation.signs 32 30 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3a983a07370627691874196414031a4907190a970216061205210a39863946094b7648193a983a083a073b4537062769143918091509140919641734190317190 box27516_2_gram8_run0_eq (box27516_2_gram8_run32_eq)

def box27516_2_gram8 : Tree 12 := .close 62 0x7065657460745074765475b365b3b7a375a354a3ba73b76370626352769152617341602171902190a4709270974092306120321073a8a398609465b3a983a07370627691874196414031a4907190a970216061205210a39863946094b7648193a983a083a073b4537062769143918091509140919641734190317190
private theorem box27516_2_gram8_checked : box27516_2_gram8.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram8_run (by decide +kernel)

private def box27516_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram7_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_2_gram9_run0 : Option (Grid 12) := box27516_2_gram9_run0Rows.map Grid.ofRows
private theorem box27516_2_gram9_run0_eq : (box27516_2_gram7_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_2_gram9_run0 := by decide +kernel

private theorem box27516_2_gram9_run : box27516_2_gram7_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_2_gram9_run0 :=
  box27516_2_gram9_run0_eq

def box27516_2_gram9 : Tree 12 := .close 1 0x9051
private theorem box27516_2_gram9_checked : box27516_2_gram9.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram9_run (by decide +kernel)

def box27516_2_gram7 : Tree 12 := .split 11 0xa398a983a398a983a398a983a398a970a05454915091 1 9 (83608925691214) box27516_2_gram8 box27516_2_gram9
private theorem box27516_2_gram7_checked : box27516_2_gram7.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram7_run box27516_2_gram7_left_eq box27516_2_gram7_right_eq box27516_2_gram8_checked box27516_2_gram9_checked

private def box27516_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram6_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_2_gram10_run0 : Option (Grid 12) := box27516_2_gram10_run0Rows.map Grid.ofRows
private theorem box27516_2_gram10_run0_eq : (box27516_2_gram6_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_2_gram10_run0 := by decide +kernel

private theorem box27516_2_gram10_run : box27516_2_gram6_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_2_gram10_run0 :=
  box27516_2_gram10_run0_eq

private def box27516_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram10_run0 0 0 1 9 (83608925691214) false).map Grid.toRows)
private def box27516_2_gram10_left : Option (Grid 12) := box27516_2_gram10_leftRows.map Grid.ofRows
private theorem box27516_2_gram10_left_eq : splitChild? row27516Orientation.signs box27516_2_gram10_run0 0 0 1 9 (83608925691214) false = box27516_2_gram10_left := by decide +kernel

private def box27516_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram10_run0 0 0 1 9 (83608925691214) true).map Grid.toRows)
private def box27516_2_gram10_right : Option (Grid 12) := box27516_2_gram10_rightRows.map Grid.ofRows
private theorem box27516_2_gram10_right_eq : splitChild? row27516Orientation.signs box27516_2_gram10_run0 0 0 1 9 (83608925691214) true = box27516_2_gram10_right := by decide +kernel

private def box27516_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram10_left.bind (run row27516Orientation.signs 32 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021719021909270974092306120321075a873a86394609465b370627691849187419641403171902160612063946094819370627691849143914091964190317190))).map Grid.toRows)
private def box27516_2_gram11_run0 : Option (Grid 12) := box27516_2_gram11_run0Rows.map Grid.ofRows
private theorem box27516_2_gram11_run0_eq : (box27516_2_gram10_left.bind (run row27516Orientation.signs 32 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021719021909270974092306120321075a873a86394609465b370627691849187419641403171902160612063946094819370627691849143914091964190317190)) = box27516_2_gram11_run0 := by decide +kernel

private def box27516_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram11_run0.bind (run row27516Orientation.signs 32 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021))).map Grid.toRows)
private def box27516_2_gram11_run32 : Option (Grid 12) := box27516_2_gram11_run32Rows.map Grid.ofRows
private theorem box27516_2_gram11_run32_eq : (box27516_2_gram11_run0.bind (run row27516Orientation.signs 32 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021)) = box27516_2_gram11_run32 := by decide +kernel

private def box27516_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram11_run32.bind (run row27516Orientation.signs 11 0x70656074706476b375b365b36573b763b7537092b762))).map Grid.toRows)
private def box27516_2_gram11_run64 : Option (Grid 12) := box27516_2_gram11_run64Rows.map Grid.ofRows
private theorem box27516_2_gram11_run64_eq : (box27516_2_gram11_run32.bind (run row27516Orientation.signs 11 0x70656074706476b375b365b36573b763b7537092b762)) = box27516_2_gram11_run64 := by decide +kernel

private theorem box27516_2_gram11_run : box27516_2_gram10_left.bind (run row27516Orientation.signs 75 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021719021909270974092306120321075a873a86394609465b370627691849187419641403171902160612063946094819370627691849143914091964190317190) = box27516_2_gram11_run64 :=
  run_from_eq row27516Orientation.signs 32 43 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021719021909270974092306120321075a873a86394609465b370627691849187419641403171902160612063946094819370627691849143914091964190317190 box27516_2_gram11_run0_eq (run_from_eq row27516Orientation.signs 32 11 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021 box27516_2_gram11_run32_eq (box27516_2_gram11_run64_eq))

def box27516_2_gram11 : Tree 12 := .close 75 0x70656074706476b375b365b36573b763b7537092b7627352753253619261526132615061923163216021219097409230762061205210321075a873a885a75097609465b3756370627691926187419641734163416021719021909270974092306120321075a873a86394609465b370627691849187419641403171902160612063946094819370627691849143914091964190317190
private theorem box27516_2_gram11_checked : box27516_2_gram11.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram11_run (by decide +kernel)

private def box27516_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram10_right.bind (run row27516Orientation.signs 32 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a97092709740923061203210a3986094a054706276914031a4907190a970216063946094a05484938193a08370627691549143918091509140919641734190317190))).map Grid.toRows)
private def box27516_2_gram12_run0 : Option (Grid 12) := box27516_2_gram12_run0Rows.map Grid.ofRows
private theorem box27516_2_gram12_run0_eq : (box27516_2_gram10_right.bind (run row27516Orientation.signs 32 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a97092709740923061203210a3986094a054706276914031a4907190a970216063946094a05484938193a08370627691549143918091509140919641734190317190)) = box27516_2_gram12_run0 := by decide +kernel

private def box27516_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram12_run0.bind (run row27516Orientation.signs 32 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a970))).map Grid.toRows)
private def box27516_2_gram12_run32 : Option (Grid 12) := box27516_2_gram12_run32Rows.map Grid.ofRows
private theorem box27516_2_gram12_run32_eq : (box27516_2_gram12_run0.bind (run row27516Orientation.signs 32 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a970)) = box27516_2_gram12_run32 := by decide +kernel

private def box27516_2_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram12_run32.bind (run row27516Orientation.signs 1 0x7064))).map Grid.toRows)
private def box27516_2_gram12_run64 : Option (Grid 12) := box27516_2_gram12_run64Rows.map Grid.ofRows
private theorem box27516_2_gram12_run64_eq : (box27516_2_gram12_run32.bind (run row27516Orientation.signs 1 0x7064)) = box27516_2_gram12_run64 := by decide +kernel

private theorem box27516_2_gram12_run : box27516_2_gram10_right.bind (run row27516Orientation.signs 65 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a97092709740923061203210a3986094a054706276914031a4907190a970216063946094a05484938193a08370627691549143918091509140919641734190317190) = box27516_2_gram12_run64 :=
  run_from_eq row27516Orientation.signs 32 33 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a97092709740923061203210a3986094a054706276914031a4907190a970216063946094a05484938193a08370627691549143918091509140919641734190317190 box27516_2_gram12_run0_eq (run_from_eq row27516Orientation.signs 32 1 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a970 box27516_2_gram12_run32_eq (box27516_2_gram12_run64_eq))

def box27516_2_gram12 : Tree 12 := .close 65 0x70647654705465b375a354a3709263727691926196419231602171902190a4709270974092306120321073a8a3986094a983a073706276918741964171902190a97092709740923061203210a3986094a054706276914031a4907190a970216063946094a05484938193a08370627691549143918091509140919641734190317190
private theorem box27516_2_gram12_checked : box27516_2_gram12.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram12_run (by decide +kernel)

def box27516_2_gram10 : Tree 12 := .split 1 0x8593 1 9 (83608925691214) box27516_2_gram11 box27516_2_gram12
private theorem box27516_2_gram10_checked : box27516_2_gram10.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram10_run box27516_2_gram10_left_eq box27516_2_gram10_right_eq box27516_2_gram11_checked box27516_2_gram12_checked

def box27516_2_gram6 : Tree 12 := .split 17 0x73a870627691874171907062769171907062769160948193a0834391809196419031 5 9 (-124717253824374) box27516_2_gram7 box27516_2_gram10
private theorem box27516_2_gram6_checked : box27516_2_gram6.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram6_run box27516_2_gram6_left_eq box27516_2_gram6_right_eq box27516_2_gram7_checked box27516_2_gram10_checked

def box27516_2_gram4 : Tree 12 := .split 0 0x0 1 9 (71147668147712) box27516_2_gram5 box27516_2_gram6
private theorem box27516_2_gram4_checked : box27516_2_gram4.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram4_run box27516_2_gram4_left_eq box27516_2_gram4_right_eq box27516_2_gram5_checked box27516_2_gram6_checked

def box27516_2_gram2 : Tree 12 := .split 2 0x71946091 5 9 (-146211142092257) box27516_2_gram3 box27516_2_gram4
private theorem box27516_2_gram2_checked : box27516_2_gram2.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram2_run box27516_2_gram2_left_eq box27516_2_gram2_right_eq box27516_2_gram3_checked box27516_2_gram4_checked

private def box27516_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram1_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_2_gram13_run0 : Option (Grid 12) := box27516_2_gram13_run0Rows.map Grid.ofRows
private theorem box27516_2_gram13_run0_eq : (box27516_2_gram1_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_2_gram13_run0 := by decide +kernel

private theorem box27516_2_gram13_run : box27516_2_gram1_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_2_gram13_run0 :=
  box27516_2_gram13_run0_eq

private def box27516_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram13_run0 0 0 1 9 (120992698321722) false).map Grid.toRows)
private def box27516_2_gram13_left : Option (Grid 12) := box27516_2_gram13_leftRows.map Grid.ofRows
private theorem box27516_2_gram13_left_eq : splitChild? row27516Orientation.signs box27516_2_gram13_run0 0 0 1 9 (120992698321722) false = box27516_2_gram13_left := by decide +kernel

private def box27516_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram13_run0 0 0 1 9 (120992698321722) true).map Grid.toRows)
private def box27516_2_gram13_right : Option (Grid 12) := box27516_2_gram13_rightRows.map Grid.ofRows
private theorem box27516_2_gram13_right_eq : splitChild? row27516Orientation.signs box27516_2_gram13_run0 0 0 1 9 (120992698321722) true = box27516_2_gram13_right := by decide +kernel

private def box27516_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram13_left.bind (run row27516Orientation.signs 8 0x60947062769140317194439160919031))).map Grid.toRows)
private def box27516_2_gram14_run0 : Option (Grid 12) := box27516_2_gram14_run0Rows.map Grid.ofRows
private theorem box27516_2_gram14_run0_eq : (box27516_2_gram13_left.bind (run row27516Orientation.signs 8 0x60947062769140317194439160919031)) = box27516_2_gram14_run0 := by decide +kernel

private theorem box27516_2_gram14_run : box27516_2_gram13_left.bind (run row27516Orientation.signs 8 0x60947062769140317194439160919031) = box27516_2_gram14_run0 :=
  box27516_2_gram14_run0_eq

private def box27516_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram14_run0 0 0 5 9 (-123008248702139) false).map Grid.toRows)
private def box27516_2_gram14_left : Option (Grid 12) := box27516_2_gram14_leftRows.map Grid.ofRows
private theorem box27516_2_gram14_left_eq : splitChild? row27516Orientation.signs box27516_2_gram14_run0 0 0 5 9 (-123008248702139) false = box27516_2_gram14_left := by decide +kernel

private def box27516_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram14_run0 0 0 5 9 (-123008248702139) true).map Grid.toRows)
private def box27516_2_gram14_right : Option (Grid 12) := box27516_2_gram14_rightRows.map Grid.ofRows
private theorem box27516_2_gram14_right_eq : splitChild? row27516Orientation.signs box27516_2_gram14_run0 0 0 5 9 (-123008248702139) true = box27516_2_gram14_right := by decide +kernel

private def box27516_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram14_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_2_gram15_run0 : Option (Grid 12) := box27516_2_gram15_run0Rows.map Grid.ofRows
private theorem box27516_2_gram15_run0_eq : (box27516_2_gram14_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_2_gram15_run0 := by decide +kernel

private theorem box27516_2_gram15_run : box27516_2_gram14_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_2_gram15_run0 :=
  box27516_2_gram15_run0_eq

def box27516_2_gram15 : Tree 12 := .close 1 0x9051
private theorem box27516_2_gram15_checked : box27516_2_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram15_run (by decide +kernel)

private theorem box27516_2_gram16_run : box27516_2_gram14_right.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram14_right :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram14_right

private def box27516_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram14_right 0 0 1 9 (108531440778219) false).map Grid.toRows)
private def box27516_2_gram16_left : Option (Grid 12) := box27516_2_gram16_leftRows.map Grid.ofRows
private theorem box27516_2_gram16_left_eq : splitChild? row27516Orientation.signs box27516_2_gram14_right 0 0 1 9 (108531440778219) false = box27516_2_gram16_left := by decide +kernel

private def box27516_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram14_right 0 0 1 9 (108531440778219) true).map Grid.toRows)
private def box27516_2_gram16_right : Option (Grid 12) := box27516_2_gram16_rightRows.map Grid.ofRows
private theorem box27516_2_gram16_right_eq : splitChild? row27516Orientation.signs box27516_2_gram14_right 0 0 1 9 (108531440778219) true = box27516_2_gram16_right := by decide +kernel

private def box27516_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram16_left.bind (run row27516Orientation.signs 32 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a39863946094706276918741964171902180a9708270974087408230612032106094a05470627691809154314031719021605210609484938193a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_2_gram17_run0 : Option (Grid 12) := box27516_2_gram17_run0Rows.map Grid.ofRows
private theorem box27516_2_gram17_run0_eq : (box27516_2_gram16_left.bind (run row27516Orientation.signs 32 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a39863946094706276918741964171902180a9708270974087408230612032106094a05470627691809154314031719021605210609484938193a083706276915491439180915091964190317190)) = box27516_2_gram17_run0 := by decide +kernel

private def box27516_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram17_run0.bind (run row27516Orientation.signs 32 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a398639460947062769187419641))).map Grid.toRows)
private def box27516_2_gram17_run32 : Option (Grid 12) := box27516_2_gram17_run32Rows.map Grid.ofRows
private theorem box27516_2_gram17_run32_eq : (box27516_2_gram17_run0.bind (run row27516Orientation.signs 32 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a398639460947062769187419641)) = box27516_2_gram17_run32 := by decide +kernel

private def box27516_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram17_run32.bind (run row27516Orientation.signs 9 0x765465b375a354a3635252612180a4708270))).map Grid.toRows)
private def box27516_2_gram17_run64 : Option (Grid 12) := box27516_2_gram17_run64Rows.map Grid.ofRows
private theorem box27516_2_gram17_run64_eq : (box27516_2_gram17_run32.bind (run row27516Orientation.signs 9 0x765465b375a354a3635252612180a4708270)) = box27516_2_gram17_run64 := by decide +kernel

private theorem box27516_2_gram17_run : box27516_2_gram16_left.bind (run row27516Orientation.signs 73 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a39863946094706276918741964171902180a9708270974087408230612032106094a05470627691809154314031719021605210609484938193a083706276915491439180915091964190317190) = box27516_2_gram17_run64 :=
  run_from_eq row27516Orientation.signs 32 41 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a39863946094706276918741964171902180a9708270974087408230612032106094a05470627691809154314031719021605210609484938193a083706276915491439180915091964190317190 box27516_2_gram17_run0_eq (run_from_eq row27516Orientation.signs 32 9 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a398639460947062769187419641 box27516_2_gram17_run32_eq (box27516_2_gram17_run64_eq))

def box27516_2_gram17 : Tree 12 := .close 73 0x765465b375a354a3635252612180a47082708230321073a8a398a098a0956394617465b3a98363727062769187419641734171902180a9708270974082306120321073a8a39863946094706276918741964171902180a9708270974087408230612032106094a05470627691809154314031719021605210609484938193a083706276915491439180915091964190317190
private theorem box27516_2_gram17_checked : box27516_2_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram17_run (by decide +kernel)

private def box27516_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram16_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_2_gram18_run0 : Option (Grid 12) := box27516_2_gram18_run0Rows.map Grid.ofRows
private theorem box27516_2_gram18_run0_eq : (box27516_2_gram16_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_2_gram18_run0 := by decide +kernel

private theorem box27516_2_gram18_run : box27516_2_gram16_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_2_gram18_run0 :=
  box27516_2_gram18_run0_eq

def box27516_2_gram18 : Tree 12 := .close 1 0x9051
private theorem box27516_2_gram18_checked : box27516_2_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram18_run (by decide +kernel)

def box27516_2_gram16 : Tree 12 := .split 0 0x0 1 9 (108531440778219) box27516_2_gram17 box27516_2_gram18
private theorem box27516_2_gram16_checked : box27516_2_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram16_run box27516_2_gram16_left_eq box27516_2_gram16_right_eq box27516_2_gram17_checked box27516_2_gram18_checked

def box27516_2_gram14 : Tree 12 := .split 8 0x60947062769140317194439160919031 5 9 (-123008248702139) box27516_2_gram15 box27516_2_gram16
private theorem box27516_2_gram14_checked : box27516_2_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram14_run box27516_2_gram14_left_eq box27516_2_gram14_right_eq box27516_2_gram15_checked box27516_2_gram16_checked

private def box27516_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram13_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_2_gram19_run0 : Option (Grid 12) := box27516_2_gram19_run0Rows.map Grid.ofRows
private theorem box27516_2_gram19_run0_eq : (box27516_2_gram13_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_2_gram19_run0 := by decide +kernel

private theorem box27516_2_gram19_run : box27516_2_gram13_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_2_gram19_run0 :=
  box27516_2_gram19_run0_eq

def box27516_2_gram19 : Tree 12 := .close 1 0x9051
private theorem box27516_2_gram19_checked : box27516_2_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram19_run (by decide +kernel)

def box27516_2_gram13 : Tree 12 := .split 1 0x96b1 1 9 (120992698321722) box27516_2_gram14 box27516_2_gram19
private theorem box27516_2_gram13_checked : box27516_2_gram13.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram13_run box27516_2_gram13_left_eq box27516_2_gram13_right_eq box27516_2_gram14_checked box27516_2_gram19_checked

def box27516_2_gram1 : Tree 12 := .split 0 0x0 1 9 (96070183234717) box27516_2_gram2 box27516_2_gram13
theorem box27516_2_gram1_checked : box27516_2_gram1.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram1_run box27516_2_gram1_left_eq box27516_2_gram1_right_eq box27516_2_gram2_checked box27516_2_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
