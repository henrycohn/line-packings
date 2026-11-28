module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2134_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram2150_run0 : Option (Grid 12) := box27686_31_gram2150_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2150_run0_eq : (box27686_31_gram2134_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram2150_run0 := by decide +kernel

private theorem box27686_31_gram2150_run : box27686_31_gram2134_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram2150_run0 :=
  box27686_31_gram2150_run0_eq

private def box27686_31_gram2150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2150_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2150_left : Option (Grid 12) := box27686_31_gram2150_leftRows.map Grid.ofRows
private theorem box27686_31_gram2150_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2150_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2150_left := by decide +kernel

private def box27686_31_gram2150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2150_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2150_right : Option (Grid 12) := box27686_31_gram2150_rightRows.map Grid.ofRows
private theorem box27686_31_gram2150_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2150_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2150_right := by decide +kernel

private def box27686_31_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2150_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031))).map Grid.toRows)
private def box27686_31_gram2151_run0 : Option (Grid 12) := box27686_31_gram2151_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2151_run0_eq : (box27686_31_gram2150_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031)) = box27686_31_gram2151_run0 := by decide +kernel

private theorem box27686_31_gram2151_run : box27686_31_gram2150_left.bind (run row27686Orientation.signs 9 0x637276536372765363722173327053717031) = box27686_31_gram2151_run0 :=
  box27686_31_gram2151_run0_eq

private def box27686_31_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2151_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2151_left : Option (Grid 12) := box27686_31_gram2151_leftRows.map Grid.ofRows
private theorem box27686_31_gram2151_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2151_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2151_left := by decide +kernel

private def box27686_31_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2151_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2151_right : Option (Grid 12) := box27686_31_gram2151_rightRows.map Grid.ofRows
private theorem box27686_31_gram2151_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2151_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2151_right := by decide +kernel

private def box27686_31_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2151_left.bind (run row27686Orientation.signs 32 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b86175978386717621983061758173807387a176216175817387a17621617581737621617576216175763287a1637161a56175a653765391436352537143a75273817387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2152_run0 : Option (Grid 12) := box27686_31_gram2152_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2152_run0_eq : (box27686_31_gram2151_left.bind (run row27686Orientation.signs 32 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b86175978386717621983061758173807387a176216175817387a17621617581737621617576216175763287a1637161a56175a653765391436352537143a75273817387a175a1a471a371)) = box27686_31_gram2152_run0 := by decide +kernel

private def box27686_31_gram2152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2152_run0.bind (run row27686Orientation.signs 32 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b861759783867176219830))).map Grid.toRows)
private def box27686_31_gram2152_run32 : Option (Grid 12) := box27686_31_gram2152_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2152_run32_eq : (box27686_31_gram2152_run0.bind (run row27686Orientation.signs 32 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b861759783867176219830)) = box27686_31_gram2152_run32 := by decide +kernel

private def box27686_31_gram2152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2152_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6819382738073))).map Grid.toRows)
private def box27686_31_gram2152_run64 : Option (Grid 12) := box27686_31_gram2152_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2152_run64_eq : (box27686_31_gram2152_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6819382738073)) = box27686_31_gram2152_run64 := by decide +kernel

private theorem box27686_31_gram2152_run : box27686_31_gram2151_left.bind (run row27686Orientation.signs 70 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b86175978386717621983061758173807387a176216175817387a17621617581737621617576216175763287a1637161a56175a653765391436352537143a75273817387a175a1a471a371) = box27686_31_gram2152_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b86175978386717621983061758173807387a176216175817387a17621617581737621617576216175763287a1637161a56175a653765391436352537143a75273817387a175a1a471a371 box27686_31_gram2152_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b861759783867176219830 box27686_31_gram2152_run32_eq (box27686_31_gram2152_run64_eq))

private def box27686_31_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2152_run64 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2152_left : Option (Grid 12) := box27686_31_gram2152_leftRows.map Grid.ofRows
private theorem box27686_31_gram2152_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2152_run64 0 0 1 7 (-35863253350089) false = box27686_31_gram2152_left := by decide +kernel

private def box27686_31_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2152_run64 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2152_right : Option (Grid 12) := box27686_31_gram2152_rightRows.map Grid.ofRows
private theorem box27686_31_gram2152_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2152_run64 0 0 1 7 (-35863253350089) true = box27686_31_gram2152_right := by decide +kernel

private def box27686_31_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2152_left.bind (run row27686Orientation.signs 8 0x60828072607287a17681608182617031))).map Grid.toRows)
private def box27686_31_gram2153_run0 : Option (Grid 12) := box27686_31_gram2153_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2153_run0_eq : (box27686_31_gram2152_left.bind (run row27686Orientation.signs 8 0x60828072607287a17681608182617031)) = box27686_31_gram2153_run0 := by decide +kernel

private theorem box27686_31_gram2153_run : box27686_31_gram2152_left.bind (run row27686Orientation.signs 8 0x60828072607287a17681608182617031) = box27686_31_gram2153_run0 :=
  box27686_31_gram2153_run0_eq

def box27686_31_gram2153 : Tree 12 := .close 8 0x60828072607287a17681608182617031
private theorem box27686_31_gram2153_checked : box27686_31_gram2153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2152_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2153_run (by decide +kernel)

private def box27686_31_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2152_right.bind (run row27686Orientation.signs 8 0x60828072607287a17681608186718261))).map Grid.toRows)
private def box27686_31_gram2154_run0 : Option (Grid 12) := box27686_31_gram2154_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2154_run0_eq : (box27686_31_gram2152_right.bind (run row27686Orientation.signs 8 0x60828072607287a17681608186718261)) = box27686_31_gram2154_run0 := by decide +kernel

private theorem box27686_31_gram2154_run : box27686_31_gram2152_right.bind (run row27686Orientation.signs 8 0x60828072607287a17681608186718261) = box27686_31_gram2154_run0 :=
  box27686_31_gram2154_run0_eq

def box27686_31_gram2154 : Tree 12 := .close 8 0x60828072607287a17681608186718261
private theorem box27686_31_gram2154_checked : box27686_31_gram2154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2152_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2154_run (by decide +kernel)

def box27686_31_gram2152 : Tree 12 := .split 70 0x86b996b898b681938273807387a19671867186b996b898b661758193978396718671762186b996b898b66175978396718671762196b898b6617596718671762196b86175978386717621983061758173807387a176216175817387a17621617581737621617576216175763287a1637161a56175a653765391436352537143a75273817387a175a1a471a371 1 7 (-35863253350089) box27686_31_gram2153 box27686_31_gram2154
private theorem box27686_31_gram2152_checked : box27686_31_gram2152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2151_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2152_run box27686_31_gram2152_left_eq box27686_31_gram2152_right_eq box27686_31_gram2153_checked box27686_31_gram2154_checked

private def box27686_31_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2151_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b86175867176216175817376216175607287a1762161759783762184a08490983061a581738073a6537653914363525371405143a7617587a35273a073507375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2155_run0 : Option (Grid 12) := box27686_31_gram2155_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2155_run0_eq : (box27686_31_gram2151_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b86175867176216175817376216175607287a1762161759783762184a08490983061a581738073a6537653914363525371405143a7617587a35273a073507375a154a1a471a371)) = box27686_31_gram2155_run0 := by decide +kernel

private def box27686_31_gram2155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2155_run0.bind (run row27686Orientation.signs 31 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b8617586717621))).map Grid.toRows)
private def box27686_31_gram2155_run32 : Option (Grid 12) := box27686_31_gram2155_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2155_run32_eq : (box27686_31_gram2155_run0.bind (run row27686Orientation.signs 31 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b8617586717621)) = box27686_31_gram2155_run32 := by decide +kernel

private theorem box27686_31_gram2155_run : box27686_31_gram2151_right.bind (run row27686Orientation.signs 63 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b86175867176216175817376216175607287a1762161759783762184a08490983061a581738073a6537653914363525371405143a7617587a35273a073507375a154a1a471a371) = box27686_31_gram2155_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b86175867176216175817376216175607287a1762161759783762184a08490983061a581738073a6537653914363525371405143a7617587a35273a073507375a154a1a471a371 box27686_31_gram2155_run0_eq (box27686_31_gram2155_run32_eq)

def box27686_31_gram2155 : Tree 12 := .close 63 0x64909680648086b996b860a898b6967186717621849086b996b898b664a581939783a6719671867186b996b898b6617596718671762196b86175867176216175817376216175607287a1762161759783762184a08490983061a581738073a6537653914363525371405143a7617587a35273a073507375a154a1a471a371
private theorem box27686_31_gram2155_checked : box27686_31_gram2155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2151_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2155_run (by decide +kernel)

def box27686_31_gram2151 : Tree 12 := .split 9 0x637276536372765363722173327053717031 1 10 (92051113150987) box27686_31_gram2152 box27686_31_gram2155
private theorem box27686_31_gram2151_checked : box27686_31_gram2151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2150_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2151_run box27686_31_gram2151_left_eq box27686_31_gram2151_right_eq box27686_31_gram2152_checked box27686_31_gram2155_checked

private def box27686_31_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2150_right.bind (run row27686Orientation.signs 6 0x21733270a2735073a3717031))).map Grid.toRows)
private def box27686_31_gram2156_run0 : Option (Grid 12) := box27686_31_gram2156_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2156_run0_eq : (box27686_31_gram2150_right.bind (run row27686Orientation.signs 6 0x21733270a2735073a3717031)) = box27686_31_gram2156_run0 := by decide +kernel

private theorem box27686_31_gram2156_run : box27686_31_gram2150_right.bind (run row27686Orientation.signs 6 0x21733270a2735073a3717031) = box27686_31_gram2156_run0 :=
  box27686_31_gram2156_run0_eq

private def box27686_31_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2156_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2156_left : Option (Grid 12) := box27686_31_gram2156_leftRows.map Grid.ofRows
private theorem box27686_31_gram2156_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2156_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2156_left := by decide +kernel

private def box27686_31_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2156_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2156_right : Option (Grid 12) := box27686_31_gram2156_rightRows.map Grid.ofRows
private theorem box27686_31_gram2156_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2156_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2156_right := by decide +kernel

private def box27686_31_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2156_left.bind (run row27686Orientation.signs 15 0x637276536372765363726175405150318173765354715371637287a175a1))).map Grid.toRows)
private def box27686_31_gram2157_run0 : Option (Grid 12) := box27686_31_gram2157_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2157_run0_eq : (box27686_31_gram2156_left.bind (run row27686Orientation.signs 15 0x637276536372765363726175405150318173765354715371637287a175a1)) = box27686_31_gram2157_run0 := by decide +kernel

private theorem box27686_31_gram2157_run : box27686_31_gram2156_left.bind (run row27686Orientation.signs 15 0x637276536372765363726175405150318173765354715371637287a175a1) = box27686_31_gram2157_run0 :=
  box27686_31_gram2157_run0_eq

private def box27686_31_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2157_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2157_left : Option (Grid 12) := box27686_31_gram2157_leftRows.map Grid.ofRows
private theorem box27686_31_gram2157_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2157_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2157_left := by decide +kernel

private def box27686_31_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2157_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2157_right : Option (Grid 12) := box27686_31_gram2157_rightRows.map Grid.ofRows
private theorem box27686_31_gram2157_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2157_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2157_right := by decide +kernel

private def box27686_31_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2157_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371a271405195415031762184a021a06370983043a7617587a36173a07380736073914363726072763287a175a154a1a4715471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_31_gram2158_run0 : Option (Grid 12) := box27686_31_gram2158_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2158_run0_eq : (box27686_31_gram2157_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371a271405195415031762184a021a06370983043a7617587a36173a07380736073914363726072763287a175a154a1a4715471a371637153714371a27132717031)) = box27686_31_gram2158_run0 := by decide +kernel

private def box27686_31_gram2158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2158_run0.bind (run row27686Orientation.signs 24 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371))).map Grid.toRows)
private def box27686_31_gram2158_run32 : Option (Grid 12) := box27686_31_gram2158_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2158_run32_eq : (box27686_31_gram2158_run0.bind (run row27686Orientation.signs 24 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371)) = box27686_31_gram2158_run32 := by decide +kernel

private theorem box27686_31_gram2158_run : box27686_31_gram2157_left.bind (run row27686Orientation.signs 56 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371a271405195415031762184a021a06370983043a7617587a36173a07380736073914363726072763287a175a154a1a4715471a371637153714371a27132717031) = box27686_31_gram2158_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371a271405195415031762184a021a06370983043a7617587a36173a07380736073914363726072763287a175a154a1a4715471a371637153714371a27132717031 box27686_31_gram2158_run0_eq (box27686_31_gram2158_run32_eq)

def box27686_31_gram2158 : Tree 12 := .close 56 0x762121a07680618086b996b8967586756175608484939783867385738173807397536453984364715471637153714371a271405195415031762184a021a06370983043a7617587a36173a07380736073914363726072763287a175a154a1a4715471a371637153714371a27132717031
private theorem box27686_31_gram2158_checked : box27686_31_gram2158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2157_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2158_run (by decide +kernel)

private def box27686_31_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2157_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762121a0983096b861759783867381738073914390436352763263715371a27121a06370327098306175607587a35273a073807350737653a072607275a1a37153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2159_run0 : Option (Grid 12) := box27686_31_gram2159_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2159_run0_eq : (box27686_31_gram2157_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586719571762121a0983096b861759783867381738073914390436352763263715371a27121a06370327098306175607587a35273a073807350737653a072607275a1a37153714371a2717031)) = box27686_31_gram2159_run0 := by decide +kernel

private def box27686_31_gram2159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2159_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675637586719571762121a0983096b8))).map Grid.toRows)
private def box27686_31_gram2159_run32 : Option (Grid 12) := box27686_31_gram2159_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2159_run32_eq : (box27686_31_gram2159_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675637586719571762121a0983096b8)) = box27686_31_gram2159_run32 := by decide +kernel

private theorem box27686_31_gram2159_run : box27686_31_gram2157_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b69675637586719571762121a0983096b861759783867381738073914390436352763263715371a27121a06370327098306175607587a35273a073807350737653a072607275a1a37153714371a2717031) = box27686_31_gram2159_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b69675637586719571762121a0983096b861759783867381738073914390436352763263715371a27121a06370327098306175607587a35273a073807350737653a072607275a1a37153714371a2717031 box27686_31_gram2159_run0_eq (box27686_31_gram2159_run32_eq)

def box27686_31_gram2159 : Tree 12 := .close 44 0x63b996b8b39898b69675637586719571762121a0983096b861759783867381738073914390436352763263715371a27121a06370327098306175607587a35273a073807350737653a072607275a1a37153714371a2717031
private theorem box27686_31_gram2159_checked : box27686_31_gram2159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2157_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2159_run (by decide +kernel)

def box27686_31_gram2157 : Tree 12 := .split 15 0x637276536372765363726175405150318173765354715371637287a175a1 1 7 (-35863253350089) box27686_31_gram2158 box27686_31_gram2159
private theorem box27686_31_gram2157_checked : box27686_31_gram2157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2156_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2157_run box27686_31_gram2157_left_eq box27686_31_gram2157_right_eq box27686_31_gram2158_checked box27686_31_gram2159_checked

private def box27686_31_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2156_right.bind (run row27686Orientation.signs 14 0x637276536372765363724051527376536372547153717653637275a1))).map Grid.toRows)
private def box27686_31_gram2160_run0 : Option (Grid 12) := box27686_31_gram2160_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2160_run0_eq : (box27686_31_gram2156_right.bind (run row27686Orientation.signs 14 0x637276536372765363724051527376536372547153717653637275a1)) = box27686_31_gram2160_run0 := by decide +kernel

private theorem box27686_31_gram2160_run : box27686_31_gram2156_right.bind (run row27686Orientation.signs 14 0x637276536372765363724051527376536372547153717653637275a1) = box27686_31_gram2160_run0 :=
  box27686_31_gram2160_run0_eq

private def box27686_31_gram2160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2160_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2160_left : Option (Grid 12) := box27686_31_gram2160_leftRows.map Grid.ofRows
private theorem box27686_31_gram2160_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2160_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2160_left := by decide +kernel

private def box27686_31_gram2160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2160_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2160_right : Option (Grid 12) := box27686_31_gram2160_rightRows.map Grid.ofRows
private theorem box27686_31_gram2160_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2160_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2160_right := by decide +kernel

private def box27686_31_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2160_left.bind (run row27686Orientation.signs 32 0x85628261862186b996b89675867561759783867385738273527398436371537143719541762198a084a032a021a03270a94043a761a5a67587a3a0738073a6539143a072635287a175a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2161_run0 : Option (Grid 12) := box27686_31_gram2161_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2161_run0_eq : (box27686_31_gram2160_left.bind (run row27686Orientation.signs 32 0x85628261862186b996b89675867561759783867385738273527398436371537143719541762198a084a032a021a03270a94043a761a5a67587a3a0738073a6539143a072635287a175a154a1a4715471a37153714371a2717031)) = box27686_31_gram2161_run0 := by decide +kernel

private def box27686_31_gram2161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2161_run0.bind (run row27686Orientation.signs 13 0x85628261862186b996b896758675617597838673857382735273))).map Grid.toRows)
private def box27686_31_gram2161_run32 : Option (Grid 12) := box27686_31_gram2161_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2161_run32_eq : (box27686_31_gram2161_run0.bind (run row27686Orientation.signs 13 0x85628261862186b996b896758675617597838673857382735273)) = box27686_31_gram2161_run32 := by decide +kernel

private theorem box27686_31_gram2161_run : box27686_31_gram2160_left.bind (run row27686Orientation.signs 45 0x85628261862186b996b89675867561759783867385738273527398436371537143719541762198a084a032a021a03270a94043a761a5a67587a3a0738073a6539143a072635287a175a154a1a4715471a37153714371a2717031) = box27686_31_gram2161_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x85628261862186b996b89675867561759783867385738273527398436371537143719541762198a084a032a021a03270a94043a761a5a67587a3a0738073a6539143a072635287a175a154a1a4715471a37153714371a2717031 box27686_31_gram2161_run0_eq (box27686_31_gram2161_run32_eq)

def box27686_31_gram2161 : Tree 12 := .close 45 0x85628261862186b996b89675867561759783867385738273527398436371537143719541762198a084a032a021a03270a94043a761a5a67587a3a0738073a6539143a072635287a175a154a1a4715471a37153714371a2717031
private theorem box27686_31_gram2161_checked : box27686_31_gram2161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2160_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2161_run (by decide +kernel)

private def box27686_31_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2160_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621983096b8867561758673857381738073762121a0983061a5617587a3a0738073a65391439043a072635287a175a1a371637153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2162_run0 : Option (Grid 12) := box27686_31_gram2162_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2162_run0_eq : (box27686_31_gram2160_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783867195417621983096b8867561758673857381738073762121a0983061a5617587a3a0738073a65391439043a072635287a175a1a371637153714371a2717031)) = box27686_31_gram2162_run0 := by decide +kernel

private def box27686_31_gram2162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2162_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563759783))).map Grid.toRows)
private def box27686_31_gram2162_run32 : Option (Grid 12) := box27686_31_gram2162_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2162_run32_eq : (box27686_31_gram2162_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563759783)) = box27686_31_gram2162_run32 := by decide +kernel

private theorem box27686_31_gram2162_run : box27686_31_gram2160_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6967563759783867195417621983096b8867561758673857381738073762121a0983061a5617587a3a0738073a65391439043a072635287a175a1a371637153714371a2717031) = box27686_31_gram2162_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967563759783867195417621983096b8867561758673857381738073762121a0983061a5617587a3a0738073a65391439043a072635287a175a1a371637153714371a2717031 box27686_31_gram2162_run0_eq (box27686_31_gram2162_run32_eq)

def box27686_31_gram2162 : Tree 12 := .close 39 0x63b996b8b39898b6967563759783867195417621983096b8867561758673857381738073762121a0983061a5617587a3a0738073a65391439043a072635287a175a1a371637153714371a2717031
private theorem box27686_31_gram2162_checked : box27686_31_gram2162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2160_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2162_run (by decide +kernel)

def box27686_31_gram2160 : Tree 12 := .split 14 0x637276536372765363724051527376536372547153717653637275a1 1 7 (-35863253350089) box27686_31_gram2161 box27686_31_gram2162
private theorem box27686_31_gram2160_checked : box27686_31_gram2160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2156_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2160_run box27686_31_gram2160_left_eq box27686_31_gram2160_right_eq box27686_31_gram2161_checked box27686_31_gram2162_checked

def box27686_31_gram2156 : Tree 12 := .split 6 0x21733270a2735073a3717031 1 10 (92051113150987) box27686_31_gram2157 box27686_31_gram2160
private theorem box27686_31_gram2156_checked : box27686_31_gram2156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2150_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2156_run box27686_31_gram2156_left_eq box27686_31_gram2156_right_eq box27686_31_gram2157_checked box27686_31_gram2160_checked

def box27686_31_gram2150 : Tree 12 := .split 1 0x75a1 3 7 (98393156724221) box27686_31_gram2151 box27686_31_gram2156
theorem box27686_31_gram2150_checked : box27686_31_gram2150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2134_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2150_run box27686_31_gram2150_left_eq box27686_31_gram2150_right_eq box27686_31_gram2151_checked box27686_31_gram2156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
