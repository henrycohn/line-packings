module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram74_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_2_gram104_run0 : Option (Grid 12) := box30300_2_gram104_run0Rows.map Grid.ofRows
private theorem box30300_2_gram104_run0_eq : (box30300_2_gram74_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_2_gram104_run0 := by decide +kernel

private theorem box30300_2_gram104_run : box30300_2_gram74_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_2_gram104_run0 :=
  box30300_2_gram104_run0_eq

private def box30300_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram104_run0 0 0 5 6 (108743803479107) false).map Grid.toRows)
private def box30300_2_gram104_left : Option (Grid 12) := box30300_2_gram104_leftRows.map Grid.ofRows
private theorem box30300_2_gram104_left_eq : splitChild? row30300Orientation.signs box30300_2_gram104_run0 0 0 5 6 (108743803479107) false = box30300_2_gram104_left := by decide +kernel

private def box30300_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram104_run0 0 0 5 6 (108743803479107) true).map Grid.toRows)
private def box30300_2_gram104_right : Option (Grid 12) := box30300_2_gram104_rightRows.map Grid.ofRows
private theorem box30300_2_gram104_right_eq : splitChild? row30300Orientation.signs box30300_2_gram104_run0 0 0 5 6 (108743803479107) true = box30300_2_gram104_right := by decide +kernel

private def box30300_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram104_left.bind (run row30300Orientation.signs 8 0x21a4b1949154b2985486a26582658564))).map Grid.toRows)
private def box30300_2_gram105_run0 : Option (Grid 12) := box30300_2_gram105_run0Rows.map Grid.ofRows
private theorem box30300_2_gram105_run0_eq : (box30300_2_gram104_left.bind (run row30300Orientation.signs 8 0x21a4b1949154b2985486a26582658564)) = box30300_2_gram105_run0 := by decide +kernel

private theorem box30300_2_gram105_run : box30300_2_gram104_left.bind (run row30300Orientation.signs 8 0x21a4b1949154b2985486a26582658564) = box30300_2_gram105_run0 :=
  box30300_2_gram105_run0_eq

private def box30300_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram105_run0 0 0 5 6 (93245424553237) false).map Grid.toRows)
private def box30300_2_gram105_left : Option (Grid 12) := box30300_2_gram105_leftRows.map Grid.ofRows
private theorem box30300_2_gram105_left_eq : splitChild? row30300Orientation.signs box30300_2_gram105_run0 0 0 5 6 (93245424553237) false = box30300_2_gram105_left := by decide +kernel

private def box30300_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram105_run0 0 0 5 6 (93245424553237) true).map Grid.toRows)
private def box30300_2_gram105_right : Option (Grid 12) := box30300_2_gram105_rightRows.map Grid.ofRows
private theorem box30300_2_gram105_right_eq : splitChild? row30300Orientation.signs box30300_2_gram105_run0 0 0 5 6 (93245424553237) true = box30300_2_gram105_right := by decide +kernel

private def box30300_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram105_left.bind (run row30300Orientation.signs 4 0x93b8b36131202165))).map Grid.toRows)
private def box30300_2_gram106_run0 : Option (Grid 12) := box30300_2_gram106_run0Rows.map Grid.ofRows
private theorem box30300_2_gram106_run0_eq : (box30300_2_gram105_left.bind (run row30300Orientation.signs 4 0x93b8b36131202165)) = box30300_2_gram106_run0 := by decide +kernel

private theorem box30300_2_gram106_run : box30300_2_gram105_left.bind (run row30300Orientation.signs 4 0x93b8b36131202165) = box30300_2_gram106_run0 :=
  box30300_2_gram106_run0_eq

private def box30300_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram106_run0 0 0 4 5 (122817422007319) false).map Grid.toRows)
private def box30300_2_gram106_left : Option (Grid 12) := box30300_2_gram106_leftRows.map Grid.ofRows
private theorem box30300_2_gram106_left_eq : splitChild? row30300Orientation.signs box30300_2_gram106_run0 0 0 4 5 (122817422007319) false = box30300_2_gram106_left := by decide +kernel

private def box30300_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram106_run0 0 0 4 5 (122817422007319) true).map Grid.toRows)
private def box30300_2_gram106_right : Option (Grid 12) := box30300_2_gram106_rightRows.map Grid.ofRows
private theorem box30300_2_gram106_right_eq : splitChild? row30300Orientation.signs box30300_2_gram106_run0 0 0 4 5 (122817422007319) true = box30300_2_gram106_right := by decide +kernel

private def box30300_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram106_left.bind (run row30300Orientation.signs 10 0x61848154a6b1ba6181968195b194856496549154))).map Grid.toRows)
private def box30300_2_gram107_run0 : Option (Grid 12) := box30300_2_gram107_run0Rows.map Grid.ofRows
private theorem box30300_2_gram107_run0_eq : (box30300_2_gram106_left.bind (run row30300Orientation.signs 10 0x61848154a6b1ba6181968195b194856496549154)) = box30300_2_gram107_run0 := by decide +kernel

private theorem box30300_2_gram107_run : box30300_2_gram106_left.bind (run row30300Orientation.signs 10 0x61848154a6b1ba6181968195b194856496549154) = box30300_2_gram107_run0 :=
  box30300_2_gram107_run0_eq

private def box30300_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram107_run0 0 0 5 6 (85496235090302) false).map Grid.toRows)
private def box30300_2_gram107_left : Option (Grid 12) := box30300_2_gram107_leftRows.map Grid.ofRows
private theorem box30300_2_gram107_left_eq : splitChild? row30300Orientation.signs box30300_2_gram107_run0 0 0 5 6 (85496235090302) false = box30300_2_gram107_left := by decide +kernel

private def box30300_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram107_run0 0 0 5 6 (85496235090302) true).map Grid.toRows)
private def box30300_2_gram107_right : Option (Grid 12) := box30300_2_gram107_rightRows.map Grid.ofRows
private theorem box30300_2_gram107_right_eq : splitChild? row30300Orientation.signs box30300_2_gram107_run0 0 0 5 6 (85496235090302) true = box30300_2_gram107_right := by decide +kernel

private def box30300_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram107_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba63a8b59892a5a1958195968521652194618498644392a6b1ba61a3619361a941a195819596859864a9548154a9424251312096857465a2658265b16521658564))).map Grid.toRows)
private def box30300_2_gram108_run0 : Option (Grid 12) := box30300_2_gram108_run0Rows.map Grid.ofRows
private theorem box30300_2_gram108_run0_eq : (box30300_2_gram107_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba63a8b59892a5a1958195968521652194618498644392a6b1ba61a3619361a941a195819596859864a9548154a9424251312096857465a2658265b16521658564)) = box30300_2_gram108_run0 := by decide +kernel

private def box30300_2_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram108_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba))).map Grid.toRows)
private def box30300_2_gram108_run32 : Option (Grid 12) := box30300_2_gram108_run32Rows.map Grid.ofRows
private theorem box30300_2_gram108_run32_eq : (box30300_2_gram108_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba)) = box30300_2_gram108_run32 := by decide +kernel

private def box30300_2_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram108_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265))).map Grid.toRows)
private def box30300_2_gram108_run64 : Option (Grid 12) := box30300_2_gram108_run64Rows.map Grid.ofRows
private theorem box30300_2_gram108_run64_eq : (box30300_2_gram108_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265)) = box30300_2_gram108_run64 := by decide +kernel

private def box30300_2_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram108_run64.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a792a58195a3429732b36193614251))).map Grid.toRows)
private def box30300_2_gram108_run96 : Option (Grid 12) := box30300_2_gram108_run96Rows.map Grid.ofRows
private theorem box30300_2_gram108_run96_eq : (box30300_2_gram108_run64.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a792a58195a3429732b36193614251)) = box30300_2_gram108_run96 := by decide +kernel

private theorem box30300_2_gram108_run : box30300_2_gram107_left.bind (run row30300Orientation.signs 108 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba63a8b59892a5a1958195968521652194618498644392a6b1ba61a3619361a941a195819596859864a9548154a9424251312096857465a2658265b16521658564) = box30300_2_gram108_run96 :=
  run_from_eq row30300Orientation.signs 32 76 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba63a8b59892a5a1958195968521652194618498644392a6b1ba61a3619361a941a195819596859864a9548154a9424251312096857465a2658265b16521658564 box30300_2_gram108_run0_eq (run_from_eq row30300Orientation.signs 32 44 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba box30300_2_gram108_run32_eq (run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265 box30300_2_gram108_run64_eq (box30300_2_gram108_run96_eq)))

def box30300_2_gram108 : Tree 12 := .close 108 0x32103298319893b7b3a792a58195a3429732b361936142513120a210321063a893b7b3a772b697b575a472a431a4a0434382a652a342743240a1a210321075ba74b972a8b59831a498648763a0434382a21032109685b265a26531a4a0434382a042405150213210216531a421946184986443825042a6b1ba61b361a361321072b6319693b7b3a797b5b361a361425140515021312075ba63a8b59892a5a1958195968521652194618498644392a6b1ba61a3619361a941a195819596859864a9548154a9424251312096857465a2658265b16521658564
private theorem box30300_2_gram108_checked : box30300_2_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram107_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram108_run (by decide +kernel)

private def box30300_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram107_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b797b5a1959285b8657465216575a4b1946184a95498548154a942a6b1ba61b361a361312075bab5988195b4657465a2658265b1652165619498648564a6549654))).map Grid.toRows)
private def box30300_2_gram109_run0 : Option (Grid 12) := box30300_2_gram109_run0Rows.map Grid.ofRows
private theorem box30300_2_gram109_run0_eq : (box30300_2_gram107_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b797b5a1959285b8657465216575a4b1946184a95498548154a942a6b1ba61b361a361312075bab5988195b4657465a2658265b1652165619498648564a6549654)) = box30300_2_gram109_run0 := by decide +kernel

private def box30300_2_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram109_run0.bind (run row30300Orientation.signs 23 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b7))).map Grid.toRows)
private def box30300_2_gram109_run32 : Option (Grid 12) := box30300_2_gram109_run32Rows.map Grid.ofRows
private theorem box30300_2_gram109_run32_eq : (box30300_2_gram109_run0.bind (run row30300Orientation.signs 23 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b7)) = box30300_2_gram109_run32 := by decide +kernel

private theorem box30300_2_gram109_run : box30300_2_gram107_right.bind (run row30300Orientation.signs 55 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b797b5a1959285b8657465216575a4b1946184a95498548154a942a6b1ba61b361a361312075bab5988195b4657465a2658265b1652165619498648564a6549654) = box30300_2_gram109_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b797b5a1959285b8657465216575a4b1946184a95498548154a942a6b1ba61b361a361312075bab5988195b4657465a2658265b1652165619498648564a6549654 box30300_2_gram109_run0_eq (box30300_2_gram109_run32_eq)

def box30300_2_gram109 : Tree 12 := .close 55 0x93212130312032103298319893b7b3a7319697b58195928575a49842b361a36193614251312075ba63a8b59893b797b5a1959285b8657465216575a4b1946184a95498548154a942a6b1ba61b361a361312075bab5988195b4657465a2658265b1652165619498648564a6549654
private theorem box30300_2_gram109_checked : box30300_2_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram107_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram109_run (by decide +kernel)

def box30300_2_gram107 : Tree 12 := .split 10 0x61848154a6b1ba6181968195b194856496549154 5 6 (85496235090302) box30300_2_gram108 box30300_2_gram109
private theorem box30300_2_gram107_checked : box30300_2_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram106_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram107_run box30300_2_gram107_left_eq box30300_2_gram107_right_eq box30300_2_gram108_checked box30300_2_gram109_checked

private def box30300_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram106_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5819575a498549154b3619361314075bab598ba865486b86574658265b165b594b194619498648564a654965491544051))).map Grid.toRows)
private def box30300_2_gram110_run0 : Option (Grid 12) := box30300_2_gram110_run0Rows.map Grid.ofRows
private theorem box30300_2_gram110_run0_eq : (box30300_2_gram106_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5819575a498549154b3619361314075bab598ba865486b86574658265b165b594b194619498648564a654965491544051)) = box30300_2_gram110_run0 := by decide +kernel

private theorem box30300_2_gram110_run : box30300_2_gram106_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5819575a498549154b3619361314075bab598ba865486b86574658265b165b594b194619498648564a654965491544051) = box30300_2_gram110_run0 :=
  box30300_2_gram110_run0_eq

def box30300_2_gram110 : Tree 12 := .close 32 0x32103298319893b7b37697b576b576a5819575a498549154b3619361314075bab598ba865486b86574658265b165b594b194619498648564a654965491544051
private theorem box30300_2_gram110_checked : box30300_2_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram106_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram110_run (by decide +kernel)

def box30300_2_gram106 : Tree 12 := .split 4 0x93b8b36131202165 4 5 (122817422007319) box30300_2_gram107 box30300_2_gram110
private theorem box30300_2_gram106_checked : box30300_2_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram105_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram106_run box30300_2_gram106_left_eq box30300_2_gram106_right_eq box30300_2_gram107_checked box30300_2_gram110_checked

private def box30300_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram105_right.bind (run row30300Orientation.signs 32 0x9673976376a163919361312096b8329893b793b6b37697b5a1b576a5719592858265216575a4b594b194618485649854965491548154ba61b361312075ba54b9b5988196ba65b865b4657465b16521659864b5648564a6549654))).map Grid.toRows)
private def box30300_2_gram111_run0 : Option (Grid 12) := box30300_2_gram111_run0Rows.map Grid.ofRows
private theorem box30300_2_gram111_run0_eq : (box30300_2_gram105_right.bind (run row30300Orientation.signs 32 0x9673976376a163919361312096b8329893b793b6b37697b5a1b576a5719592858265216575a4b594b194618485649854965491548154ba61b361312075ba54b9b5988196ba65b865b4657465b16521659864b5648564a6549654)) = box30300_2_gram111_run0 := by decide +kernel

private def box30300_2_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram111_run0.bind (run row30300Orientation.signs 13 0x9673976376a163919361312096b8329893b793b6b37697b5a1b5))).map Grid.toRows)
private def box30300_2_gram111_run32 : Option (Grid 12) := box30300_2_gram111_run32Rows.map Grid.ofRows
private theorem box30300_2_gram111_run32_eq : (box30300_2_gram111_run0.bind (run row30300Orientation.signs 13 0x9673976376a163919361312096b8329893b793b6b37697b5a1b5)) = box30300_2_gram111_run32 := by decide +kernel

private theorem box30300_2_gram111_run : box30300_2_gram105_right.bind (run row30300Orientation.signs 45 0x9673976376a163919361312096b8329893b793b6b37697b5a1b576a5719592858265216575a4b594b194618485649854965491548154ba61b361312075ba54b9b5988196ba65b865b4657465b16521659864b5648564a6549654) = box30300_2_gram111_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x9673976376a163919361312096b8329893b793b6b37697b5a1b576a5719592858265216575a4b594b194618485649854965491548154ba61b361312075ba54b9b5988196ba65b865b4657465b16521659864b5648564a6549654 box30300_2_gram111_run0_eq (box30300_2_gram111_run32_eq)

def box30300_2_gram111 : Tree 12 := .close 45 0x9673976376a163919361312096b8329893b793b6b37697b5a1b576a5719592858265216575a4b594b194618485649854965491548154ba61b361312075ba54b9b5988196ba65b865b4657465b16521659864b5648564a6549654
private theorem box30300_2_gram111_checked : box30300_2_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram111_run (by decide +kernel)

def box30300_2_gram105 : Tree 12 := .split 8 0x21a4b1949154b2985486a26582658564 5 6 (93245424553237) box30300_2_gram106 box30300_2_gram111
private theorem box30300_2_gram105_checked : box30300_2_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram105_run box30300_2_gram105_left_eq box30300_2_gram105_right_eq box30300_2_gram106_checked box30300_2_gram111_checked

private def box30300_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram104_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_2_gram112_run0 : Option (Grid 12) := box30300_2_gram112_run0Rows.map Grid.ofRows
private theorem box30300_2_gram112_run0_eq : (box30300_2_gram104_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_2_gram112_run0 := by decide +kernel

private theorem box30300_2_gram112_run : box30300_2_gram104_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_2_gram112_run0 :=
  box30300_2_gram112_run0_eq

def box30300_2_gram112 : Tree 12 := .close 1 0x6054
private theorem box30300_2_gram112_checked : box30300_2_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram112_run (by decide +kernel)

def box30300_2_gram104 : Tree 12 := .split 2 0xb465a654 5 6 (108743803479107) box30300_2_gram105 box30300_2_gram112
theorem box30300_2_gram104_checked : box30300_2_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram104_run box30300_2_gram104_left_eq box30300_2_gram104_right_eq box30300_2_gram105_checked box30300_2_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
