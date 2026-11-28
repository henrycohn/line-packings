module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram70_right.bind (run row27658Orientation.signs 6 0x917485419740975354717310))).map Grid.toRows)
private def box27658_5_gram96_run0 : Option (Grid 12) := box27658_5_gram96_run0Rows.map Grid.ofRows
private theorem box27658_5_gram96_run0_eq : (box27658_5_gram70_right.bind (run row27658Orientation.signs 6 0x917485419740975354717310)) = box27658_5_gram96_run0 := by decide +kernel

private theorem box27658_5_gram96_run : box27658_5_gram70_right.bind (run row27658Orientation.signs 6 0x917485419740975354717310) = box27658_5_gram96_run0 :=
  box27658_5_gram96_run0_eq

private def box27658_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram96_run0 0 0 0 7 (100805217387496) false).map Grid.toRows)
private def box27658_5_gram96_left : Option (Grid 12) := box27658_5_gram96_leftRows.map Grid.ofRows
private theorem box27658_5_gram96_left_eq : splitChild? row27658Orientation.signs box27658_5_gram96_run0 0 0 0 7 (100805217387496) false = box27658_5_gram96_left := by decide +kernel

private def box27658_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram96_run0 0 0 0 7 (100805217387496) true).map Grid.toRows)
private def box27658_5_gram96_right : Option (Grid 12) := box27658_5_gram96_rightRows.map Grid.ofRows
private theorem box27658_5_gram96_right_eq : splitChild? row27658Orientation.signs box27658_5_gram96_run0 0 0 0 7 (100805217387496) true = box27658_5_gram96_right := by decide +kernel

private def box27658_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram96_left.bind (run row27658Orientation.signs 25 0xb690619760977632762132106132b281b29092708270b1702170974042302130b0845074b083807376534371407132707310))).map Grid.toRows)
private def box27658_5_gram97_run0 : Option (Grid 12) := box27658_5_gram97_run0Rows.map Grid.ofRows
private theorem box27658_5_gram97_run0_eq : (box27658_5_gram96_left.bind (run row27658Orientation.signs 25 0xb690619760977632762132106132b281b29092708270b1702170974042302130b0845074b083807376534371407132707310)) = box27658_5_gram97_run0 := by decide +kernel

private theorem box27658_5_gram97_run : box27658_5_gram96_left.bind (run row27658Orientation.signs 25 0xb690619760977632762132106132b281b29092708270b1702170974042302130b0845074b083807376534371407132707310) = box27658_5_gram97_run0 :=
  box27658_5_gram97_run0_eq

private def box27658_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram97_run0 0 0 1 7 (-71829301980833) false).map Grid.toRows)
private def box27658_5_gram97_left : Option (Grid 12) := box27658_5_gram97_leftRows.map Grid.ofRows
private theorem box27658_5_gram97_left_eq : splitChild? row27658Orientation.signs box27658_5_gram97_run0 0 0 1 7 (-71829301980833) false = box27658_5_gram97_left := by decide +kernel

private def box27658_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram97_run0 0 0 1 7 (-71829301980833) true).map Grid.toRows)
private def box27658_5_gram97_right : Option (Grid 12) := box27658_5_gram97_rightRows.map Grid.ofRows
private theorem box27658_5_gram97_right_eq : splitChild? row27658Orientation.signs box27658_5_gram97_run0 0 0 1 7 (-71829301980833) true = box27658_5_gram97_right := by decide +kernel

private def box27658_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram97_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b5216197b296b18492537632b6215321b69098709270b17091709740954032106197b296b284b0848073613254718271527142718071507140719231917021707310))).map Grid.toRows)
private def box27658_5_gram98_run0 : Option (Grid 12) := box27658_5_gram98_run0Rows.map Grid.ofRows
private theorem box27658_5_gram98_run0_eq : (box27658_5_gram97_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b5216197b296b18492537632b6215321b69098709270b17091709740954032106197b296b284b0848073613254718271527142718071507140719231917021707310)) = box27658_5_gram98_run0 := by decide +kernel

private def box27658_5_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram98_run0.bind (run row27658Orientation.signs 20 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b521))).map Grid.toRows)
private def box27658_5_gram98_run32 : Option (Grid 12) := box27658_5_gram98_run32Rows.map Grid.ofRows
private theorem box27658_5_gram98_run32_eq : (box27658_5_gram98_run0.bind (run row27658Orientation.signs 20 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b521)) = box27658_5_gram98_run32 := by decide +kernel

private theorem box27658_5_gram98_run : box27658_5_gram97_left.bind (run row27658Orientation.signs 52 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b5216197b296b18492537632b6215321b69098709270b17091709740954032106197b296b284b0848073613254718271527142718071507140719231917021707310) = box27658_5_gram98_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b5216197b296b18492537632b6215321b69098709270b17091709740954032106197b296b284b0848073613254718271527142718071507140719231917021707310 box27658_5_gram98_run0_eq (box27658_5_gram98_run32_eq)

def box27658_5_gram98 : Tree 12 := .close 52 0x21b8b296b1a59265a1658193a1b291b2b1826152b52165bab296a2659265b52165bab296b621b5216197b296b18492537632b6215321b69098709270b17091709740954032106197b296b284b0848073613254718271527142718071507140719231917021707310
private theorem box27658_5_gram98_checked : box27658_5_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram98_run (by decide +kernel)

private def box27658_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram97_right.bind (run row27658Orientation.signs 30 0x32b8b397b387b796b29692838271b62176219270b1709840b740974021303210b296b284b08480739253813261328271527142714071327021707310))).map Grid.toRows)
private def box27658_5_gram99_run0 : Option (Grid 12) := box27658_5_gram99_run0Rows.map Grid.ofRows
private theorem box27658_5_gram99_run0_eq : (box27658_5_gram97_right.bind (run row27658Orientation.signs 30 0x32b8b397b387b796b29692838271b62176219270b1709840b740974021303210b296b284b08480739253813261328271527142714071327021707310)) = box27658_5_gram99_run0 := by decide +kernel

private theorem box27658_5_gram99_run : box27658_5_gram97_right.bind (run row27658Orientation.signs 30 0x32b8b397b387b796b29692838271b62176219270b1709840b740974021303210b296b284b08480739253813261328271527142714071327021707310) = box27658_5_gram99_run0 :=
  box27658_5_gram99_run0_eq

def box27658_5_gram99 : Tree 12 := .close 30 0x32b8b397b387b796b29692838271b62176219270b1709840b740974021303210b296b284b08480739253813261328271527142714071327021707310
private theorem box27658_5_gram99_checked : box27658_5_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram97_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram99_run (by decide +kernel)

def box27658_5_gram97 : Tree 12 := .split 25 0xb690619760977632762132106132b281b29092708270b1702170974042302130b0845074b083807376534371407132707310 1 7 (-71829301980833) box27658_5_gram98 box27658_5_gram99
private theorem box27658_5_gram97_checked : box27658_5_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram96_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram97_run box27658_5_gram97_left_eq box27658_5_gram97_right_eq box27658_5_gram98_checked box27658_5_gram99_checked

private def box27658_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram96_right.bind (run row27658Orientation.signs 11 0xb08376536132425121702130b3978073807132707310))).map Grid.toRows)
private def box27658_5_gram100_run0 : Option (Grid 12) := box27658_5_gram100_run0Rows.map Grid.ofRows
private theorem box27658_5_gram100_run0_eq : (box27658_5_gram96_right.bind (run row27658Orientation.signs 11 0xb08376536132425121702130b3978073807132707310)) = box27658_5_gram100_run0 := by decide +kernel

private theorem box27658_5_gram100_run : box27658_5_gram96_right.bind (run row27658Orientation.signs 11 0xb08376536132425121702130b3978073807132707310) = box27658_5_gram100_run0 :=
  box27658_5_gram100_run0_eq

private def box27658_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram100_run0 0 0 1 7 (-71829301980833) false).map Grid.toRows)
private def box27658_5_gram100_left : Option (Grid 12) := box27658_5_gram100_leftRows.map Grid.ofRows
private theorem box27658_5_gram100_left_eq : splitChild? row27658Orientation.signs box27658_5_gram100_run0 0 0 1 7 (-71829301980833) false = box27658_5_gram100_left := by decide +kernel

private def box27658_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram100_run0 0 0 1 7 (-71829301980833) true).map Grid.toRows)
private def box27658_5_gram100_right : Option (Grid 12) := box27658_5_gram100_rightRows.map Grid.ofRows
private theorem box27658_5_gram100_right_eq : splitChild? row27658Orientation.signs box27658_5_gram100_run0 0 0 1 7 (-71829301980833) true = box27658_5_gram100_right := by decide +kernel

private def box27658_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram100_left.bind (run row27658Orientation.signs 21 0xb38461526532b2815321b2909270b17043509540b0845074807354718271527150714071327021707310))).map Grid.toRows)
private def box27658_5_gram101_run0 : Option (Grid 12) := box27658_5_gram101_run0Rows.map Grid.ofRows
private theorem box27658_5_gram101_run0_eq : (box27658_5_gram100_left.bind (run row27658Orientation.signs 21 0xb38461526532b2815321b2909270b17043509540b0845074807354718271527150714071327021707310)) = box27658_5_gram101_run0 := by decide +kernel

private theorem box27658_5_gram101_run : box27658_5_gram100_left.bind (run row27658Orientation.signs 21 0xb38461526532b2815321b2909270b17043509540b0845074807354718271527150714071327021707310) = box27658_5_gram101_run0 :=
  box27658_5_gram101_run0_eq

private def box27658_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram101_run0 0 0 0 7 (106649621898197) false).map Grid.toRows)
private def box27658_5_gram101_left : Option (Grid 12) := box27658_5_gram101_leftRows.map Grid.ofRows
private theorem box27658_5_gram101_left_eq : splitChild? row27658Orientation.signs box27658_5_gram101_run0 0 0 0 7 (106649621898197) false = box27658_5_gram101_left := by decide +kernel

private def box27658_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram101_run0 0 0 0 7 (106649621898197) true).map Grid.toRows)
private def box27658_5_gram101_right : Option (Grid 12) := box27658_5_gram101_rightRows.map Grid.ofRows
private theorem box27658_5_gram101_right_eq : splitChild? row27658Orientation.signs box27658_5_gram101_run0 0 0 0 7 (106649621898197) true = box27658_5_gram101_right := by decide +kernel

private def box27658_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram101_left.bind (run row27658Orientation.signs 32 0x84b2b48282b1b28184718271b296b184925381328471b621532182704270b1709540b296b284b084b6738073925390537632813261328271527142718071507140715321427032702170b7407310))).map Grid.toRows)
private def box27658_5_gram102_run0 : Option (Grid 12) := box27658_5_gram102_run0Rows.map Grid.ofRows
private theorem box27658_5_gram102_run0_eq : (box27658_5_gram101_left.bind (run row27658Orientation.signs 32 0x84b2b48282b1b28184718271b296b184925381328471b621532182704270b1709540b296b284b084b6738073925390537632813261328271527142718071507140715321427032702170b7407310)) = box27658_5_gram102_run0 := by decide +kernel

private def box27658_5_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram102_run0.bind (run row27658Orientation.signs 7 0x84b2b48282b1b28184718271b296))).map Grid.toRows)
private def box27658_5_gram102_run32 : Option (Grid 12) := box27658_5_gram102_run32Rows.map Grid.ofRows
private theorem box27658_5_gram102_run32_eq : (box27658_5_gram102_run0.bind (run row27658Orientation.signs 7 0x84b2b48282b1b28184718271b296)) = box27658_5_gram102_run32 := by decide +kernel

private theorem box27658_5_gram102_run : box27658_5_gram101_left.bind (run row27658Orientation.signs 39 0x84b2b48282b1b28184718271b296b184925381328471b621532182704270b1709540b296b284b084b6738073925390537632813261328271527142718071507140715321427032702170b7407310) = box27658_5_gram102_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x84b2b48282b1b28184718271b296b184925381328471b621532182704270b1709540b296b284b084b6738073925390537632813261328271527142718071507140715321427032702170b7407310 box27658_5_gram102_run0_eq (box27658_5_gram102_run32_eq)

def box27658_5_gram102 : Tree 12 := .close 39 0x84b2b48282b1b28184718271b296b184925381328471b621532182704270b1709540b296b284b084b6738073925390537632813261328271527142718071507140715321427032702170b7407310
private theorem box27658_5_gram102_checked : box27658_5_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram102_run (by decide +kernel)

private def box27658_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram101_right.bind (run row27658Orientation.signs 32 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284b1849253905365328132b621532182704270b170b5409540b296b284b084b67380736073925376326132827152718071507140715321427032702170b7407310))).map Grid.toRows)
private def box27658_5_gram103_run0 : Option (Grid 12) := box27658_5_gram103_run0Rows.map Grid.ofRows
private theorem box27658_5_gram103_run0_eq : (box27658_5_gram101_right.bind (run row27658Orientation.signs 32 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284b1849253905365328132b621532182704270b170b5409540b296b284b084b67380736073925376326132827152718071507140715321427032702170b7407310)) = box27658_5_gram103_run0 := by decide +kernel

private def box27658_5_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram103_run0.bind (run row27658Orientation.signs 18 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284))).map Grid.toRows)
private def box27658_5_gram103_run32 : Option (Grid 12) := box27658_5_gram103_run32Rows.map Grid.ofRows
private theorem box27658_5_gram103_run32_eq : (box27658_5_gram103_run0.bind (run row27658Orientation.signs 18 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284)) = box27658_5_gram103_run32 := by decide +kernel

private theorem box27658_5_gram103_run : box27658_5_gram101_right.bind (run row27658Orientation.signs 50 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284b1849253905365328132b621532182704270b170b5409540b296b284b084b67380736073925376326132827152718071507140715321427032702170b7407310) = box27658_5_gram103_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284b1849253905365328132b621532182704270b170b5409540b296b284b084b67380736073925376326132827152718071507140715321427032702170b7407310 box27658_5_gram103_run0_eq (box27658_5_gram103_run32_eq)

def box27658_5_gram103 : Tree 12 := .close 50 0x7062605276516051615065ba6097b587b5a6b796b6a561528571b621974065bab296b284b1849253905365328132b621532182704270b170b5409540b296b284b084b67380736073925376326132827152718071507140715321427032702170b7407310
private theorem box27658_5_gram103_checked : box27658_5_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram103_run (by decide +kernel)

def box27658_5_gram101 : Tree 12 := .split 21 0xb38461526532b2815321b2909270b17043509540b0845074807354718271527150714071327021707310 0 7 (106649621898197) box27658_5_gram102 box27658_5_gram103
private theorem box27658_5_gram101_checked : box27658_5_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram101_run box27658_5_gram101_left_eq box27658_5_gram101_right_eq box27658_5_gram102_checked box27658_5_gram103_checked

private def box27658_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621b2969253b621954053106197b296b284b1849174b28150719231b690b2909270b17098409740b084507480736073857182715271427140717621327021707310))).map Grid.toRows)
private def box27658_5_gram104_run0 : Option (Grid 12) := box27658_5_gram104_run0Rows.map Grid.ofRows
private theorem box27658_5_gram104_run0_eq : (box27658_5_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621b2969253b621954053106197b296b284b1849174b28150719231b690b2909270b17098409740b084507480736073857182715271427140717621327021707310)) = box27658_5_gram104_run0 := by decide +kernel

private def box27658_5_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram104_run0.bind (run row27658Orientation.signs 13 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621))).map Grid.toRows)
private def box27658_5_gram104_run32 : Option (Grid 12) := box27658_5_gram104_run32Rows.map Grid.ofRows
private theorem box27658_5_gram104_run32_eq : (box27658_5_gram104_run0.bind (run row27658Orientation.signs 13 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621)) = box27658_5_gram104_run32 := by decide +kernel

private theorem box27658_5_gram104_run : box27658_5_gram100_right.bind (run row27658Orientation.signs 45 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621b2969253b621954053106197b296b284b1849174b28150719231b690b2909270b17098409740b084507480736073857182715271427140717621327021707310) = box27658_5_gram104_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621b2969253b621954053106197b296b284b1849174b28150719231b690b2909270b17098409740b084507480736073857182715271427140717621327021707310 box27658_5_gram104_run0_eq (box27658_5_gram104_run32_eq)

def box27658_5_gram104 : Tree 12 := .close 45 0x21b8b2969265b174819391b2b182b72165bab587b187b721b621b2969253b621954053106197b296b284b1849174b28150719231b690b2909270b17098409740b084507480736073857182715271427140717621327021707310
private theorem box27658_5_gram104_checked : box27658_5_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram104_run (by decide +kernel)

def box27658_5_gram100 : Tree 12 := .split 11 0xb08376536132425121702130b3978073807132707310 1 7 (-71829301980833) box27658_5_gram101 box27658_5_gram104
private theorem box27658_5_gram100_checked : box27658_5_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram96_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram100_run box27658_5_gram100_left_eq box27658_5_gram100_right_eq box27658_5_gram101_checked box27658_5_gram104_checked

def box27658_5_gram96 : Tree 12 := .split 6 0x917485419740975354717310 0 7 (100805217387496) box27658_5_gram97 box27658_5_gram100
theorem box27658_5_gram96_checked : box27658_5_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram96_run box27658_5_gram96_left_eq box27658_5_gram96_right_eq box27658_5_gram97_checked box27658_5_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
