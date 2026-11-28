module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram122_right.bind (run row27658Orientation.signs 1 0x8541))).map Grid.toRows)
private def box27658_11_gram142_run0 : Option (Grid 12) := box27658_11_gram142_run0Rows.map Grid.ofRows
private theorem box27658_11_gram142_run0_eq : (box27658_11_gram122_right.bind (run row27658Orientation.signs 1 0x8541)) = box27658_11_gram142_run0 := by decide +kernel

private theorem box27658_11_gram142_run : box27658_11_gram122_right.bind (run row27658Orientation.signs 1 0x8541) = box27658_11_gram142_run0 :=
  box27658_11_gram142_run0_eq

private def box27658_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram142_run0 0 0 0 7 (102608086506629) false).map Grid.toRows)
private def box27658_11_gram142_left : Option (Grid 12) := box27658_11_gram142_leftRows.map Grid.ofRows
private theorem box27658_11_gram142_left_eq : splitChild? row27658Orientation.signs box27658_11_gram142_run0 0 0 0 7 (102608086506629) false = box27658_11_gram142_left := by decide +kernel

private def box27658_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram142_run0 0 0 0 7 (102608086506629) true).map Grid.toRows)
private def box27658_11_gram142_right : Option (Grid 12) := box27658_11_gram142_rightRows.map Grid.ofRows
private theorem box27658_11_gram142_right_eq : splitChild? row27658Orientation.signs box27658_11_gram142_run0 0 0 0 7 (102608086506629) true = box27658_11_gram142_right := by decide +kernel

private def box27658_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram142_left.bind (run row27658Orientation.signs 14 0xb2818271b290b17042302130b0845074b08380734371407132707310))).map Grid.toRows)
private def box27658_11_gram143_run0 : Option (Grid 12) := box27658_11_gram143_run0Rows.map Grid.ofRows
private theorem box27658_11_gram143_run0_eq : (box27658_11_gram142_left.bind (run row27658Orientation.signs 14 0xb2818271b290b17042302130b0845074b08380734371407132707310)) = box27658_11_gram143_run0 := by decide +kernel

private theorem box27658_11_gram143_run : box27658_11_gram142_left.bind (run row27658Orientation.signs 14 0xb2818271b290b17042302130b0845074b08380734371407132707310) = box27658_11_gram143_run0 :=
  box27658_11_gram143_run0_eq

private def box27658_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram143_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27658_11_gram143_left : Option (Grid 12) := box27658_11_gram143_leftRows.map Grid.ofRows
private theorem box27658_11_gram143_left_eq : splitChild? row27658Orientation.signs box27658_11_gram143_run0 0 0 1 7 (-75871531539907) false = box27658_11_gram143_left := by decide +kernel

private def box27658_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram143_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27658_11_gram143_right : Option (Grid 12) := box27658_11_gram143_rightRows.map Grid.ofRows
private theorem box27658_11_gram143_right_eq : splitChild? row27658Orientation.signs box27658_11_gram143_run0 0 0 1 7 (-75871531539907) true = box27658_11_gram143_right := by decide +kernel

private def box27658_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram143_left.bind (run row27658Orientation.signs 32 0x86b9b6219840b29692539053b6219540b2969053b6219540b296b695b284925390538270b170b54095405310b184b08480736152613284715471827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_11_gram144_run0 : Option (Grid 12) := box27658_11_gram144_run0Rows.map Grid.ofRows
private theorem box27658_11_gram144_run0_eq : (box27658_11_gram143_left.bind (run row27658Orientation.signs 32 0x86b9b6219840b29692539053b6219540b2969053b6219540b296b695b284925390538270b170b54095405310b184b08480736152613284715471827152714271807150714071327021707310)) = box27658_11_gram144_run0 := by decide +kernel

private def box27658_11_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram144_run0.bind (run row27658Orientation.signs 6 0x86b9b6219840b29692539053))).map Grid.toRows)
private def box27658_11_gram144_run32 : Option (Grid 12) := box27658_11_gram144_run32Rows.map Grid.ofRows
private theorem box27658_11_gram144_run32_eq : (box27658_11_gram144_run0.bind (run row27658Orientation.signs 6 0x86b9b6219840b29692539053)) = box27658_11_gram144_run32 := by decide +kernel

private theorem box27658_11_gram144_run : box27658_11_gram143_left.bind (run row27658Orientation.signs 38 0x86b9b6219840b29692539053b6219540b2969053b6219540b296b695b284925390538270b170b54095405310b184b08480736152613284715471827152714271807150714071327021707310) = box27658_11_gram144_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x86b9b6219840b29692539053b6219540b2969053b6219540b296b695b284925390538270b170b54095405310b184b08480736152613284715471827152714271807150714071327021707310 box27658_11_gram144_run0_eq (box27658_11_gram144_run32_eq)

private def box27658_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram144_run32 0 0 0 7 (97100078213662) false).map Grid.toRows)
private def box27658_11_gram144_left : Option (Grid 12) := box27658_11_gram144_leftRows.map Grid.ofRows
private theorem box27658_11_gram144_left_eq : splitChild? row27658Orientation.signs box27658_11_gram144_run32 0 0 0 7 (97100078213662) false = box27658_11_gram144_left := by decide +kernel

private def box27658_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram144_run32 0 0 0 7 (97100078213662) true).map Grid.toRows)
private def box27658_11_gram144_right : Option (Grid 12) := box27658_11_gram144_rightRows.map Grid.ofRows
private theorem box27658_11_gram144_right_eq : splitChild? row27658Orientation.signs box27658_11_gram144_run32 0 0 0 7 (97100078213662) true = box27658_11_gram144_right := by decide +kernel

private def box27658_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram144_left.bind (run row27658Orientation.signs 20 0x807484b2b482b28182708130b296b184807392538132527142714071b62153213270b17021707310))).map Grid.toRows)
private def box27658_11_gram145_run0 : Option (Grid 12) := box27658_11_gram145_run0Rows.map Grid.ofRows
private theorem box27658_11_gram145_run0_eq : (box27658_11_gram144_left.bind (run row27658Orientation.signs 20 0x807484b2b482b28182708130b296b184807392538132527142714071b62153213270b17021707310)) = box27658_11_gram145_run0 := by decide +kernel

private theorem box27658_11_gram145_run : box27658_11_gram144_left.bind (run row27658Orientation.signs 20 0x807484b2b482b28182708130b296b184807392538132527142714071b62153213270b17021707310) = box27658_11_gram145_run0 :=
  box27658_11_gram145_run0_eq

def box27658_11_gram145 : Tree 12 := .close 20 0x807484b2b482b28182708130b296b184807392538132527142714071b62153213270b17021707310
private theorem box27658_11_gram145_checked : box27658_11_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram145_run (by decide +kernel)

private def box27658_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram144_right.bind (run row27658Orientation.signs 25 0x807484b2b281827042708130b296b184b68386738073925376325271427180714071b6218621b32153213270b17021707310))).map Grid.toRows)
private def box27658_11_gram146_run0 : Option (Grid 12) := box27658_11_gram146_run0Rows.map Grid.ofRows
private theorem box27658_11_gram146_run0_eq : (box27658_11_gram144_right.bind (run row27658Orientation.signs 25 0x807484b2b281827042708130b296b184b68386738073925376325271427180714071b6218621b32153213270b17021707310)) = box27658_11_gram146_run0 := by decide +kernel

private theorem box27658_11_gram146_run : box27658_11_gram144_right.bind (run row27658Orientation.signs 25 0x807484b2b281827042708130b296b184b68386738073925376325271427180714071b6218621b32153213270b17021707310) = box27658_11_gram146_run0 :=
  box27658_11_gram146_run0_eq

def box27658_11_gram146 : Tree 12 := .close 25 0x807484b2b281827042708130b296b184b68386738073925376325271427180714071b6218621b32153213270b17021707310
private theorem box27658_11_gram146_checked : box27658_11_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram146_run (by decide +kernel)

def box27658_11_gram144 : Tree 12 := .split 38 0x86b9b6219840b29692539053b6219540b2969053b6219540b296b695b284925390538270b170b54095405310b184b08480736152613284715471827152714271807150714071327021707310 0 7 (97100078213662) box27658_11_gram145 box27658_11_gram146
private theorem box27658_11_gram144_checked : box27658_11_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram143_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram144_run box27658_11_gram144_left_eq box27658_11_gram144_right_eq box27658_11_gram145_checked box27658_11_gram146_checked

private def box27658_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram143_right.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840b7409540b296b284b184905385718471b621b296b284b1849253813261328270b170954053103210b0848073b643547143715271427150714071327021707310))).map Grid.toRows)
private def box27658_11_gram147_run0 : Option (Grid 12) := box27658_11_gram147_run0Rows.map Grid.ofRows
private theorem box27658_11_gram147_run0_eq : (box27658_11_gram143_right.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840b7409540b296b284b184905385718471b621b296b284b1849253813261328270b170954053103210b0848073b643547143715271427150714071327021707310)) = box27658_11_gram147_run0 := by decide +kernel

private def box27658_11_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram147_run0.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840))).map Grid.toRows)
private def box27658_11_gram147_run32 : Option (Grid 12) := box27658_11_gram147_run32Rows.map Grid.ofRows
private theorem box27658_11_gram147_run32_eq : (box27658_11_gram147_run0.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840)) = box27658_11_gram147_run32 := by decide +kernel

private def box27658_11_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram147_run32.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b17481636152))).map Grid.toRows)
private def box27658_11_gram147_run64 : Option (Grid 12) := box27658_11_gram147_run64Rows.map Grid.ofRows
private theorem box27658_11_gram147_run64_eq : (box27658_11_gram147_run32.bind (run row27658Orientation.signs 32 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b17481636152)) = box27658_11_gram147_run64 := by decide +kernel

private def box27658_11_gram147_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram147_run64.bind (run row27658Orientation.signs 5 0xb761b741762161ba21b8))).map Grid.toRows)
private def box27658_11_gram147_run96 : Option (Grid 12) := box27658_11_gram147_run96Rows.map Grid.ofRows
private theorem box27658_11_gram147_run96_eq : (box27658_11_gram147_run64.bind (run row27658Orientation.signs 5 0xb761b741762161ba21b8)) = box27658_11_gram147_run96 := by decide +kernel

private theorem box27658_11_gram147_run : box27658_11_gram143_right.bind (run row27658Orientation.signs 101 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840b7409540b296b284b184905385718471b621b296b284b1849253813261328270b170954053103210b0848073b643547143715271427150714071327021707310) = box27658_11_gram147_run96 :=
  run_from_eq row27658Orientation.signs 32 69 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840b7409540b296b284b184905385718471b621b296b284b1849253813261328270b170954053103210b0848073b643547143715271427150714071327021707310 box27658_11_gram147_run0_eq (run_from_eq row27658Orientation.signs 32 37 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840 box27658_11_gram147_run32_eq (run_from_eq row27658Orientation.signs 32 5 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b17481636152 box27658_11_gram147_run64_eq (box27658_11_gram147_run96_eq)))

def box27658_11_gram147 : Tree 12 := .close 101 0xb761b741762161ba21b8b29661a59265a165b17481639253a1b2b1826152613286b182b1b2818271b721b6218621327065ba63b973b8b397b587b387b187b296a2659265b174816361526132b281b721b621862165ba86b963b9b397b587b387b187b1746152b721b62165bab187b1746152b721b52165bab587b187b721b621b187b2969253b7219840b7409540b296b284b184905385718471b621b296b284b1849253813261328270b170954053103210b0848073b643547143715271427150714071327021707310
private theorem box27658_11_gram147_checked : box27658_11_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram143_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram147_run (by decide +kernel)

def box27658_11_gram143 : Tree 12 := .split 14 0xb2818271b290b17042302130b0845074b08380734371407132707310 1 7 (-75871531539907) box27658_11_gram144 box27658_11_gram147
private theorem box27658_11_gram143_checked : box27658_11_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram142_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram143_run box27658_11_gram143_left_eq box27658_11_gram143_right_eq box27658_11_gram144_checked box27658_11_gram147_checked

private def box27658_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram142_right.bind (run row27658Orientation.signs 19 0xb193b2839140b38486728271407142314031217043502130b083807343718071507132707310))).map Grid.toRows)
private def box27658_11_gram148_run0 : Option (Grid 12) := box27658_11_gram148_run0Rows.map Grid.ofRows
private theorem box27658_11_gram148_run0_eq : (box27658_11_gram142_right.bind (run row27658Orientation.signs 19 0xb193b2839140b38486728271407142314031217043502130b083807343718071507132707310)) = box27658_11_gram148_run0 := by decide +kernel

private theorem box27658_11_gram148_run : box27658_11_gram142_right.bind (run row27658Orientation.signs 19 0xb193b2839140b38486728271407142314031217043502130b083807343718071507132707310) = box27658_11_gram148_run0 :=
  box27658_11_gram148_run0_eq

private def box27658_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram148_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27658_11_gram148_left : Option (Grid 12) := box27658_11_gram148_leftRows.map Grid.ofRows
private theorem box27658_11_gram148_left_eq : splitChild? row27658Orientation.signs box27658_11_gram148_run0 0 0 1 7 (-75871531539907) false = box27658_11_gram148_left := by decide +kernel

private def box27658_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram148_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27658_11_gram148_right : Option (Grid 12) := box27658_11_gram148_rightRows.map Grid.ofRows
private theorem box27658_11_gram148_right_eq : splitChild? row27658Orientation.signs box27658_11_gram148_run0 0 0 1 7 (-75871531539907) true = box27658_11_gram148_right := by decide +kernel

private def box27658_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram148_left.bind (run row27658Orientation.signs 20 0x619791749740b38490535341435095409053b2815071534195405074847154714371827150714071))).map Grid.toRows)
private def box27658_11_gram149_run0 : Option (Grid 12) := box27658_11_gram149_run0Rows.map Grid.ofRows
private theorem box27658_11_gram149_run0_eq : (box27658_11_gram148_left.bind (run row27658Orientation.signs 20 0x619791749740b38490535341435095409053b2815071534195405074847154714371827150714071)) = box27658_11_gram149_run0 := by decide +kernel

private theorem box27658_11_gram149_run : box27658_11_gram148_left.bind (run row27658Orientation.signs 20 0x619791749740b38490535341435095409053b2815071534195405074847154714371827150714071) = box27658_11_gram149_run0 :=
  box27658_11_gram149_run0_eq

private def box27658_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram149_run0 0 0 0 7 (108116094799595) false).map Grid.toRows)
private def box27658_11_gram149_left : Option (Grid 12) := box27658_11_gram149_leftRows.map Grid.ofRows
private theorem box27658_11_gram149_left_eq : splitChild? row27658Orientation.signs box27658_11_gram149_run0 0 0 0 7 (108116094799595) false = box27658_11_gram149_left := by decide +kernel

private def box27658_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram149_run0 0 0 0 7 (108116094799595) true).map Grid.toRows)
private def box27658_11_gram149_right : Option (Grid 12) := box27658_11_gram149_rightRows.map Grid.ofRows
private theorem box27658_11_gram149_right_eq : splitChild? row27658Orientation.signs box27658_11_gram149_run0 0 0 0 7 (108116094799595) true = box27658_11_gram149_right := by decide +kernel

private def box27658_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram149_left.bind (run row27658Orientation.signs 32 0x807484b2807282b1b296b284b18492538471b62182704270954081305310b296b284b184b193817380739253b64364727632613243718271527142718071507140713270917021707310))).map Grid.toRows)
private def box27658_11_gram150_run0 : Option (Grid 12) := box27658_11_gram150_run0Rows.map Grid.ofRows
private theorem box27658_11_gram150_run0_eq : (box27658_11_gram149_left.bind (run row27658Orientation.signs 32 0x807484b2807282b1b296b284b18492538471b62182704270954081305310b296b284b184b193817380739253b64364727632613243718271527142718071507140713270917021707310)) = box27658_11_gram150_run0 := by decide +kernel

private def box27658_11_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram150_run0.bind (run row27658Orientation.signs 5 0x807484b2807282b1b296))).map Grid.toRows)
private def box27658_11_gram150_run32 : Option (Grid 12) := box27658_11_gram150_run32Rows.map Grid.ofRows
private theorem box27658_11_gram150_run32_eq : (box27658_11_gram150_run0.bind (run row27658Orientation.signs 5 0x807484b2807282b1b296)) = box27658_11_gram150_run32 := by decide +kernel

private theorem box27658_11_gram150_run : box27658_11_gram149_left.bind (run row27658Orientation.signs 37 0x807484b2807282b1b296b284b18492538471b62182704270954081305310b296b284b184b193817380739253b64364727632613243718271527142718071507140713270917021707310) = box27658_11_gram150_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x807484b2807282b1b296b284b18492538471b62182704270954081305310b296b284b184b193817380739253b64364727632613243718271527142718071507140713270917021707310 box27658_11_gram150_run0_eq (box27658_11_gram150_run32_eq)

def box27658_11_gram150 : Tree 12 := .close 37 0x807484b2807282b1b296b284b18492538471b62182704270954081305310b296b284b184b193817380739253b64364727632613243718271527142718071507140713270917021707310
private theorem box27658_11_gram150_checked : box27658_11_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram150_run (by decide +kernel)

private def box27658_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram149_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174b193b673925390536532847153419870827042709840b7409740b084917486738173807386327632613243718271527180715071407186213270217097407310))).map Grid.toRows)
private def box27658_11_gram151_run0 : Option (Grid 12) := box27658_11_gram151_run0Rows.map Grid.ofRows
private theorem box27658_11_gram151_run0_eq : (box27658_11_gram149_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174b193b673925390536532847153419870827042709840b7409740b084917486738173807386327632613243718271527180715071407186213270217097407310)) = box27658_11_gram151_run0 := by decide +kernel

private def box27658_11_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram151_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174))).map Grid.toRows)
private def box27658_11_gram151_run32 : Option (Grid 12) := box27658_11_gram151_run32Rows.map Grid.ofRows
private theorem box27658_11_gram151_run32_eq : (box27658_11_gram151_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174)) = box27658_11_gram151_run32 := by decide +kernel

private def box27658_11_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram151_run32.bind (run row27658Orientation.signs 10 0x21b8b1a6b296b6a561759265a165b593b6836352))).map Grid.toRows)
private def box27658_11_gram151_run64 : Option (Grid 12) := box27658_11_gram151_run64Rows.map Grid.ofRows
private theorem box27658_11_gram151_run64_eq : (box27658_11_gram151_run32.bind (run row27658Orientation.signs 10 0x21b8b1a6b296b6a561759265a165b593b6836352)) = box27658_11_gram151_run64 := by decide +kernel

private theorem box27658_11_gram151_run : box27658_11_gram149_right.bind (run row27658Orientation.signs 74 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174b193b673925390536532847153419870827042709840b7409740b084917486738173807386327632613243718271527180715071407186213270217097407310) = box27658_11_gram151_run64 :=
  run_from_eq row27658Orientation.signs 32 42 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174b193b673925390536532847153419870827042709840b7409740b084917486738173807386327632613243718271527180715071407186213270217097407310 box27658_11_gram151_run0_eq (run_from_eq row27658Orientation.signs 32 10 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174 box27658_11_gram151_run32_eq (box27658_11_gram151_run64_eq))

def box27658_11_gram151 : Tree 12 := .close 74 0x21b8b1a6b296b6a561759265a165b593b683635261528621b321954065ba86b9b5a6b296b593b193b683925390536152b321954065ba86b9b296917492539053b6219740b54095406197b296b284b184b0849174b193b673925390536532847153419870827042709840b7409740b084917486738173807386327632613243718271527180715071407186213270217097407310
private theorem box27658_11_gram151_checked : box27658_11_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram149_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram151_run (by decide +kernel)

def box27658_11_gram149 : Tree 12 := .split 20 0x619791749740b38490535341435095409053b2815071534195405074847154714371827150714071 0 7 (108116094799595) box27658_11_gram150 box27658_11_gram151
private theorem box27658_11_gram149_checked : box27658_11_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram148_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram149_run box27658_11_gram149_left_eq box27658_11_gram149_right_eq box27658_11_gram150_checked box27658_11_gram151_checked

private def box27658_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram148_right.bind (run row27658Orientation.signs 32 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b29691749253905397409540b69590536132507153414350b5409540b284b184b0845074b083807361527632b28184715471437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_11_gram152_run0 : Option (Grid 12) := box27658_11_gram152_run0Rows.map Grid.ofRows
private theorem box27658_11_gram152_run0_eq : (box27658_11_gram148_right.bind (run row27658Orientation.signs 32 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b29691749253905397409540b69590536132507153414350b5409540b284b184b0845074b083807361527632b28184715471437182715271427150714071327021707310)) = box27658_11_gram152_run0 := by decide +kernel

private def box27658_11_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram152_run0.bind (run row27658Orientation.signs 25 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b2969174))).map Grid.toRows)
private def box27658_11_gram152_run32 : Option (Grid 12) := box27658_11_gram152_run32Rows.map Grid.ofRows
private theorem box27658_11_gram152_run32_eq : (box27658_11_gram152_run0.bind (run row27658Orientation.signs 25 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b2969174)) = box27658_11_gram152_run32 := by decide +kernel

private theorem box27658_11_gram152_run : box27658_11_gram148_right.bind (run row27658Orientation.signs 57 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b29691749253905397409540b69590536132507153414350b5409540b284b184b0845074b083807361527632b28184715471437182715271427150714071327021707310) = box27658_11_gram152_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b29691749253905397409540b69590536132507153414350b5409540b284b184b0845074b083807361527632b28184715471437182715271427150714071327021707310 box27658_11_gram152_run0_eq (box27658_11_gram152_run32_eq)

private def box27658_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram152_run32 0 0 0 7 (108116094799595) false).map Grid.toRows)
private def box27658_11_gram152_left : Option (Grid 12) := box27658_11_gram152_leftRows.map Grid.ofRows
private theorem box27658_11_gram152_left_eq : splitChild? row27658Orientation.signs box27658_11_gram152_run32 0 0 0 7 (108116094799595) false = box27658_11_gram152_left := by decide +kernel

private def box27658_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram152_run32 0 0 0 7 (108116094799595) true).map Grid.toRows)
private def box27658_11_gram152_right : Option (Grid 12) := box27658_11_gram152_rightRows.map Grid.ofRows
private theorem box27658_11_gram152_right_eq : splitChild? row27658Orientation.signs box27658_11_gram152_run32 0 0 0 7 (108116094799595) true = box27658_11_gram152_right := by decide +kernel

private def box27658_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram152_left.bind (run row27658Orientation.signs 21 0x817484b2b482b28182704270b1708130b296b08480739253b64252714271407153214270327021707310))).map Grid.toRows)
private def box27658_11_gram153_run0 : Option (Grid 12) := box27658_11_gram153_run0Rows.map Grid.ofRows
private theorem box27658_11_gram153_run0_eq : (box27658_11_gram152_left.bind (run row27658Orientation.signs 21 0x817484b2b482b28182704270b1708130b296b08480739253b64252714271407153214270327021707310)) = box27658_11_gram153_run0 := by decide +kernel

private theorem box27658_11_gram153_run : box27658_11_gram152_left.bind (run row27658Orientation.signs 21 0x817484b2b482b28182704270b1708130b296b08480739253b64252714271407153214270327021707310) = box27658_11_gram153_run0 :=
  box27658_11_gram153_run0_eq

def box27658_11_gram153 : Tree 12 := .close 21 0x817484b2b482b28182704270b1708130b296b08480739253b64252714271407153214270327021707310
private theorem box27658_11_gram153_checked : box27658_11_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram152_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram153_run (by decide +kernel)

private def box27658_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram152_right.bind (run row27658Orientation.signs 32 0xb182b172813282b1b2818271b74021b8b296b184b084b6839253813284715341b6218621b3218270b17043509540813086b9b296b084807392539053613243715271807150714071b6213270b170217098407310))).map Grid.toRows)
private def box27658_11_gram154_run0 : Option (Grid 12) := box27658_11_gram154_run0Rows.map Grid.ofRows
private theorem box27658_11_gram154_run0_eq : (box27658_11_gram152_right.bind (run row27658Orientation.signs 32 0xb182b172813282b1b2818271b74021b8b296b184b084b6839253813284715341b6218621b3218270b17043509540813086b9b296b084807392539053613243715271807150714071b6213270b170217098407310)) = box27658_11_gram154_run0 := by decide +kernel

private def box27658_11_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram154_run0.bind (run row27658Orientation.signs 10 0xb182b172813282b1b2818271b74021b8b296b184))).map Grid.toRows)
private def box27658_11_gram154_run32 : Option (Grid 12) := box27658_11_gram154_run32Rows.map Grid.ofRows
private theorem box27658_11_gram154_run32_eq : (box27658_11_gram154_run0.bind (run row27658Orientation.signs 10 0xb182b172813282b1b2818271b74021b8b296b184)) = box27658_11_gram154_run32 := by decide +kernel

private theorem box27658_11_gram154_run : box27658_11_gram152_right.bind (run row27658Orientation.signs 42 0xb182b172813282b1b2818271b74021b8b296b184b084b6839253813284715341b6218621b3218270b17043509540813086b9b296b084807392539053613243715271807150714071b6213270b170217098407310) = box27658_11_gram154_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb182b172813282b1b2818271b74021b8b296b184b084b6839253813284715341b6218621b3218270b17043509540813086b9b296b084807392539053613243715271807150714071b6213270b170217098407310 box27658_11_gram154_run0_eq (box27658_11_gram154_run32_eq)

def box27658_11_gram154 : Tree 12 := .close 42 0xb182b172813282b1b2818271b74021b8b296b184b084b6839253813284715341b6218621b3218270b17043509540813086b9b296b084807392539053613243715271807150714071b6213270b170217098407310
private theorem box27658_11_gram154_checked : box27658_11_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram152_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram154_run (by decide +kernel)

def box27658_11_gram152 : Tree 12 := .split 57 0x6497b2969253b642b296b6426471762192709740954064976197b29692539053b642647176219740954064976197b29691749253905397409540b69590536132507153414350b5409540b284b184b0845074b083807361527632b28184715471437182715271427150714071327021707310 0 7 (108116094799595) box27658_11_gram153 box27658_11_gram154
private theorem box27658_11_gram152_checked : box27658_11_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram148_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram152_run box27658_11_gram152_left_eq box27658_11_gram152_right_eq box27658_11_gram153_checked box27658_11_gram154_checked

def box27658_11_gram148 : Tree 12 := .split 19 0xb193b2839140b38486728271407142314031217043502130b083807343718071507132707310 1 7 (-75871531539907) box27658_11_gram149 box27658_11_gram152
private theorem box27658_11_gram148_checked : box27658_11_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram142_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram148_run box27658_11_gram148_left_eq box27658_11_gram148_right_eq box27658_11_gram149_checked box27658_11_gram152_checked

def box27658_11_gram142 : Tree 12 := .split 1 0x8541 0 7 (102608086506629) box27658_11_gram143 box27658_11_gram148
theorem box27658_11_gram142_checked : box27658_11_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram142_run box27658_11_gram142_left_eq box27658_11_gram142_right_eq box27658_11_gram143_checked box27658_11_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
