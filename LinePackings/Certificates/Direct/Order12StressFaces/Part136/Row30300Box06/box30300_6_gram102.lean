module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_6_gram102_run : box30300_6_gram92_right.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram92_right :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram92_right

private def box30300_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram92_right 0 0 4 5 (128829503686215) false).map Grid.toRows)
private def box30300_6_gram102_left : Option (Grid 12) := box30300_6_gram102_leftRows.map Grid.ofRows
private theorem box30300_6_gram102_left_eq : splitChild? row30300Orientation.signs box30300_6_gram92_right 0 0 4 5 (128829503686215) false = box30300_6_gram102_left := by decide +kernel

private def box30300_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram92_right 0 0 4 5 (128829503686215) true).map Grid.toRows)
private def box30300_6_gram102_right : Option (Grid 12) := box30300_6_gram102_rightRows.map Grid.ofRows
private theorem box30300_6_gram102_right_eq : splitChild? row30300Orientation.signs box30300_6_gram92_right 0 0 4 5 (128829503686215) true = box30300_6_gram102_right := by decide +kernel

private def box30300_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram102_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_6_gram103_run0 : Option (Grid 12) := box30300_6_gram103_run0Rows.map Grid.ofRows
private theorem box30300_6_gram103_run0_eq : (box30300_6_gram102_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_6_gram103_run0 := by decide +kernel

private theorem box30300_6_gram103_run : box30300_6_gram102_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_6_gram103_run0 :=
  box30300_6_gram103_run0_eq

private def box30300_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram103_run0 0 0 5 6 (63514175458026) false).map Grid.toRows)
private def box30300_6_gram103_left : Option (Grid 12) := box30300_6_gram103_leftRows.map Grid.ofRows
private theorem box30300_6_gram103_left_eq : splitChild? row30300Orientation.signs box30300_6_gram103_run0 0 0 5 6 (63514175458026) false = box30300_6_gram103_left := by decide +kernel

private def box30300_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram103_run0 0 0 5 6 (63514175458026) true).map Grid.toRows)
private def box30300_6_gram103_right : Option (Grid 12) := box30300_6_gram103_rightRows.map Grid.ofRows
private theorem box30300_6_gram103_right_eq : splitChild? row30300Orientation.signs box30300_6_gram103_run0 0 0 5 6 (63514175458026) true = box30300_6_gram103_right := by decide +kernel

private def box30300_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram103_left.bind (run row30300Orientation.signs 11 0x5361532093b850613165619496546032965161545362))).map Grid.toRows)
private def box30300_6_gram104_run0 : Option (Grid 12) := box30300_6_gram104_run0Rows.map Grid.ofRows
private theorem box30300_6_gram104_run0_eq : (box30300_6_gram103_left.bind (run row30300Orientation.signs 11 0x5361532093b850613165619496546032965161545362)) = box30300_6_gram104_run0 := by decide +kernel

private theorem box30300_6_gram104_run : box30300_6_gram103_left.bind (run row30300Orientation.signs 11 0x5361532093b850613165619496546032965161545362) = box30300_6_gram104_run0 :=
  box30300_6_gram104_run0_eq

private def box30300_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram104_run0 0 0 4 5 (121024262486362) false).map Grid.toRows)
private def box30300_6_gram104_left : Option (Grid 12) := box30300_6_gram104_leftRows.map Grid.ofRows
private theorem box30300_6_gram104_left_eq : splitChild? row30300Orientation.signs box30300_6_gram104_run0 0 0 4 5 (121024262486362) false = box30300_6_gram104_left := by decide +kernel

private def box30300_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram104_run0 0 0 4 5 (121024262486362) true).map Grid.toRows)
private def box30300_6_gram104_right : Option (Grid 12) := box30300_6_gram104_rightRows.map Grid.ofRows
private theorem box30300_6_gram104_right_eq : splitChild? row30300Orientation.signs box30300_6_gram104_run0 0 0 4 5 (121024262486362) true = box30300_6_gram104_right := by decide +kernel

private def box30300_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram104_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b385b865a3659254ba7397329361321053a8b59893b7b3a772b697b56385b865b365a365426572a45361925142513120b598b29874b6b496a685b4658265816531652165619421949864856496549154))).map Grid.toRows)
private def box30300_6_gram105_run0 : Option (Grid 12) := box30300_6_gram105_run0Rows.map Grid.ofRows
private theorem box30300_6_gram105_run0_eq : (box30300_6_gram104_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b385b865a3659254ba7397329361321053a8b59893b7b3a772b697b56385b865b365a365426572a45361925142513120b598b29874b6b496a685b4658265816531652165619421949864856496549154)) = box30300_6_gram105_run0 := by decide +kernel

private def box30300_6_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram105_run0.bind (run row30300Orientation.signs 13 0x31203298319893b7b3a7b385b865a3659254ba73973293613210))).map Grid.toRows)
private def box30300_6_gram105_run32 : Option (Grid 12) := box30300_6_gram105_run32Rows.map Grid.ofRows
private theorem box30300_6_gram105_run32_eq : (box30300_6_gram105_run0.bind (run row30300Orientation.signs 13 0x31203298319893b7b3a7b385b865a3659254ba73973293613210)) = box30300_6_gram105_run32 := by decide +kernel

private theorem box30300_6_gram105_run : box30300_6_gram104_left.bind (run row30300Orientation.signs 45 0x31203298319893b7b3a7b385b865a3659254ba7397329361321053a8b59893b7b3a772b697b56385b865b365a365426572a45361925142513120b598b29874b6b496a685b4658265816531652165619421949864856496549154) = box30300_6_gram105_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x31203298319893b7b3a7b385b865a3659254ba7397329361321053a8b59893b7b3a772b697b56385b865b365a365426572a45361925142513120b598b29874b6b496a685b4658265816531652165619421949864856496549154 box30300_6_gram105_run0_eq (box30300_6_gram105_run32_eq)

def box30300_6_gram105 : Tree 12 := .close 45 0x31203298319893b7b3a7b385b865a3659254ba7397329361321053a8b59893b7b3a772b697b56385b865b365a365426572a45361925142513120b598b29874b6b496a685b4658265816531652165619421949864856496549154
private theorem box30300_6_gram105_checked : box30300_6_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram105_run (by decide +kernel)

private def box30300_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram104_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba619361536192513120321093b772b642b697b5b385b865b465b265216572a4b19421948164b598b29874b6b496428676a57465826581653165619498648564a6549654a2549154))).map Grid.toRows)
private def box30300_6_gram106_run0 : Option (Grid 12) := box30300_6_gram106_run0Rows.map Grid.ofRows
private theorem box30300_6_gram106_run0_eq : (box30300_6_gram104_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba619361536192513120321093b772b642b697b5b385b865b465b265216572a4b19421948164b598b29874b6b496428676a57465826581653165619498648564a6549654a2549154)) = box30300_6_gram106_run0 := by decide +kernel

private def box30300_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram106_run0.bind (run row30300Orientation.signs 24 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba61936153619251))).map Grid.toRows)
private def box30300_6_gram106_run32 : Option (Grid 12) := box30300_6_gram106_run32Rows.map Grid.ofRows
private theorem box30300_6_gram106_run32_eq : (box30300_6_gram106_run0.bind (run row30300Orientation.signs 24 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba61936153619251)) = box30300_6_gram106_run32 := by decide +kernel

private theorem box30300_6_gram106_run : box30300_6_gram104_right.bind (run row30300Orientation.signs 56 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba619361536192513120321093b772b642b697b5b385b865b465b265216572a4b19421948164b598b29874b6b496428676a57465826581653165619498648564a6549654a2549154) = box30300_6_gram106_run32 :=
  run_from_eq row30300Orientation.signs 32 24 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba619361536192513120321093b772b642b697b5b385b865b465b265216572a4b19421948164b598b29874b6b496428676a57465826581653165619498648564a6549654a2549154 box30300_6_gram106_run0_eq (box30300_6_gram106_run32_eq)

def box30300_6_gram106 : Tree 12 := .close 56 0x32103298319893b7b37676b5b3856385765492547583973275ba87b974b9b598539893b7b3859732ba619361536192513120321093b772b642b697b5b385b865b465b265216572a4b19421948164b598b29874b6b496428676a57465826581653165619498648564a6549654a2549154
private theorem box30300_6_gram106_checked : box30300_6_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram104_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram106_run (by decide +kernel)

def box30300_6_gram104 : Tree 12 := .split 11 0x5361532093b850613165619496546032965161545362 4 5 (121024262486362) box30300_6_gram105 box30300_6_gram106
private theorem box30300_6_gram104_checked : box30300_6_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram104_run box30300_6_gram104_left_eq box30300_6_gram104_right_eq box30300_6_gram105_checked box30300_6_gram106_checked

private def box30300_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram103_right.bind (run row30300Orientation.signs 2 0x7465b165))).map Grid.toRows)
private def box30300_6_gram107_run0 : Option (Grid 12) := box30300_6_gram107_run0Rows.map Grid.ofRows
private theorem box30300_6_gram107_run0_eq : (box30300_6_gram103_right.bind (run row30300Orientation.signs 2 0x7465b165)) = box30300_6_gram107_run0 := by decide +kernel

private theorem box30300_6_gram107_run : box30300_6_gram103_right.bind (run row30300Orientation.signs 2 0x7465b165) = box30300_6_gram107_run0 :=
  box30300_6_gram107_run0_eq

private def box30300_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram107_run0 0 0 4 5 (121024262486362) false).map Grid.toRows)
private def box30300_6_gram107_left : Option (Grid 12) := box30300_6_gram107_leftRows.map Grid.ofRows
private theorem box30300_6_gram107_left_eq : splitChild? row30300Orientation.signs box30300_6_gram107_run0 0 0 4 5 (121024262486362) false = box30300_6_gram107_left := by decide +kernel

private def box30300_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram107_run0 0 0 4 5 (121024262486362) true).map Grid.toRows)
private def box30300_6_gram107_right : Option (Grid 12) := box30300_6_gram107_rightRows.map Grid.ofRows
private theorem box30300_6_gram107_right_eq : splitChild? row30300Orientation.signs box30300_6_gram107_run0 0 0 4 5 (121024262486362) true = box30300_6_gram107_right := by decide +kernel

private def box30300_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram107_left.bind (run row30300Orientation.signs 32 0xa265a6b1a19572a4a94274b997b5a265a6b1b19453619251b465316521945342925142515320312075b993b8b598b298216561949864965496515021826521652194856491546154))).map Grid.toRows)
private def box30300_6_gram108_run0 : Option (Grid 12) := box30300_6_gram108_run0Rows.map Grid.ofRows
private theorem box30300_6_gram108_run0_eq : (box30300_6_gram107_left.bind (run row30300Orientation.signs 32 0xa265a6b1a19572a4a94274b997b5a265a6b1b19453619251b465316521945342925142515320312075b993b8b598b298216561949864965496515021826521652194856491546154)) = box30300_6_gram108_run0 := by decide +kernel

private def box30300_6_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram108_run0.bind (run row30300Orientation.signs 4 0xa265a6b1a19572a4))).map Grid.toRows)
private def box30300_6_gram108_run32 : Option (Grid 12) := box30300_6_gram108_run32Rows.map Grid.ofRows
private theorem box30300_6_gram108_run32_eq : (box30300_6_gram108_run0.bind (run row30300Orientation.signs 4 0xa265a6b1a19572a4)) = box30300_6_gram108_run32 := by decide +kernel

private theorem box30300_6_gram108_run : box30300_6_gram107_left.bind (run row30300Orientation.signs 36 0xa265a6b1a19572a4a94274b997b5a265a6b1b19453619251b465316521945342925142515320312075b993b8b598b298216561949864965496515021826521652194856491546154) = box30300_6_gram108_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0xa265a6b1a19572a4a94274b997b5a265a6b1b19453619251b465316521945342925142515320312075b993b8b598b298216561949864965496515021826521652194856491546154 box30300_6_gram108_run0_eq (box30300_6_gram108_run32_eq)

private def box30300_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram108_run32 0 0 5 6 (70755853353367) false).map Grid.toRows)
private def box30300_6_gram108_left : Option (Grid 12) := box30300_6_gram108_leftRows.map Grid.ofRows
private theorem box30300_6_gram108_left_eq : splitChild? row30300Orientation.signs box30300_6_gram108_run32 0 0 5 6 (70755853353367) false = box30300_6_gram108_left := by decide +kernel

private def box30300_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram108_run32 0 0 5 6 (70755853353367) true).map Grid.toRows)
private def box30300_6_gram108_right : Option (Grid 12) := box30300_6_gram108_rightRows.map Grid.ofRows
private theorem box30300_6_gram108_right_eq : splitChild? row30300Orientation.signs box30300_6_gram108_run32 0 0 5 6 (70755853353367) true = box30300_6_gram108_right := by decide +kernel

private def box30300_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram108_left.bind (run row30300Orientation.signs 26 0x93b7b3a7b385b865a3659732ba619361536192513120321053a893b7b3a772b6a685b385b265316521656194856496545362a361))).map Grid.toRows)
private def box30300_6_gram109_run0 : Option (Grid 12) := box30300_6_gram109_run0Rows.map Grid.ofRows
private theorem box30300_6_gram109_run0_eq : (box30300_6_gram108_left.bind (run row30300Orientation.signs 26 0x93b7b3a7b385b865a3659732ba619361536192513120321053a893b7b3a772b6a685b385b265316521656194856496545362a361)) = box30300_6_gram109_run0 := by decide +kernel

private theorem box30300_6_gram109_run : box30300_6_gram108_left.bind (run row30300Orientation.signs 26 0x93b7b3a7b385b865a3659732ba619361536192513120321053a893b7b3a772b6a685b385b265316521656194856496545362a361) = box30300_6_gram109_run0 :=
  box30300_6_gram109_run0_eq

def box30300_6_gram109 : Tree 12 := .close 26 0x93b7b3a7b385b865a3659732ba619361536192513120321053a893b7b3a772b6a685b385b265316521656194856496545362a361
private theorem box30300_6_gram109_checked : box30300_6_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram109_run (by decide +kernel)

private def box30300_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram108_right.bind (run row30300Orientation.signs 32 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154438253427432a6b1ba61936153613120321075ba74b963a8b59872b6b496a1958195ba654365b26582654265b16531652165619498648564a6549654a942a361))).map Grid.toRows)
private def box30300_6_gram110_run0 : Option (Grid 12) := box30300_6_gram110_run0Rows.map Grid.ofRows
private theorem box30300_6_gram110_run0_eq : (box30300_6_gram108_right.bind (run row30300Orientation.signs 32 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154438253427432a6b1ba61936153613120321075ba74b963a8b59872b6b496a1958195ba654365b26582654265b16531652165619498648564a6549654a942a361)) = box30300_6_gram110_run0 := by decide +kernel

private def box30300_6_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram110_run0.bind (run row30300Orientation.signs 32 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154))).map Grid.toRows)
private def box30300_6_gram110_run32 : Option (Grid 12) := box30300_6_gram110_run32Rows.map Grid.ofRows
private theorem box30300_6_gram110_run32_eq : (box30300_6_gram110_run0.bind (run row30300Orientation.signs 32 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154)) = box30300_6_gram110_run32 := by decide +kernel

private def box30300_6_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram110_run32.bind (run row30300Orientation.signs 3 0x329797b63276))).map Grid.toRows)
private def box30300_6_gram110_run64 : Option (Grid 12) := box30300_6_gram110_run64Rows.map Grid.ofRows
private theorem box30300_6_gram110_run64_eq : (box30300_6_gram110_run32.bind (run row30300Orientation.signs 3 0x329797b63276)) = box30300_6_gram110_run64 := by decide +kernel

private theorem box30300_6_gram110_run : box30300_6_gram108_right.bind (run row30300Orientation.signs 67 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154438253427432a6b1ba61936153613120321075ba74b963a8b59872b6b496a1958195ba654365b26582654265b16531652165619498648564a6549654a942a361) = box30300_6_gram110_run64 :=
  run_from_eq row30300Orientation.signs 32 35 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154438253427432a6b1ba61936153613120321075ba74b963a8b59872b6b496a1958195ba654365b26582654265b16531652165619498648564a6549654a942a361 box30300_6_gram110_run0_eq (run_from_eq row30300Orientation.signs 32 3 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154 box30300_6_gram110_run32_eq (box30300_6_gram110_run64_eq))

def box30300_6_gram110 : Tree 12 := .close 67 0x329797b6327676b576a572a5769372937583a2434392938243825362a34297329361321075ba87b963a8b5985398319893b7b3a797b5b385b865a36575a472a4219492548154438253427432a6b1ba61936153613120321075ba74b963a8b59872b6b496a1958195ba654365b26582654265b16531652165619498648564a6549654a942a361
private theorem box30300_6_gram110_checked : box30300_6_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram110_run (by decide +kernel)

def box30300_6_gram108 : Tree 12 := .split 36 0xa265a6b1a19572a4a94274b997b5a265a6b1b19453619251b465316521945342925142515320312075b993b8b598b298216561949864965496515021826521652194856491546154 5 6 (70755853353367) box30300_6_gram109 box30300_6_gram110
private theorem box30300_6_gram108_checked : box30300_6_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram107_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram108_run box30300_6_gram108_left_eq box30300_6_gram108_right_eq box30300_6_gram109_checked box30300_6_gram110_checked

private def box30300_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram107_right.bind (run row30300Orientation.signs 32 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba61936153619251425131405320312093b8b598b19896857465216575a4618498648164405150218196b28674a581959685b465746582652165b194619421948564a6549654a25491545042))).map Grid.toRows)
private def box30300_6_gram111_run0 : Option (Grid 12) := box30300_6_gram111_run0Rows.map Grid.ofRows
private theorem box30300_6_gram111_run0_eq : (box30300_6_gram107_right.bind (run row30300Orientation.signs 32 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba61936153619251425131405320312093b8b598b19896857465216575a4618498648164405150218196b28674a581959685b465746582652165b194619421948564a6549654a25491545042)) = box30300_6_gram111_run0 := by decide +kernel

private def box30300_6_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram111_run0.bind (run row30300Orientation.signs 32 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba6193615361925142513140))).map Grid.toRows)
private def box30300_6_gram111_run32 : Option (Grid 12) := box30300_6_gram111_run32Rows.map Grid.ofRows
private theorem box30300_6_gram111_run32_eq : (box30300_6_gram111_run0.bind (run row30300Orientation.signs 32 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba6193615361925142513140)) = box30300_6_gram111_run32 := by decide +kernel

private def box30300_6_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram111_run32.bind (run row30300Orientation.signs 26 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a4986470429732))).map Grid.toRows)
private def box30300_6_gram111_run64 : Option (Grid 12) := box30300_6_gram111_run64Rows.map Grid.ofRows
private theorem box30300_6_gram111_run64_eq : (box30300_6_gram111_run32.bind (run row30300Orientation.signs 26 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a4986470429732)) = box30300_6_gram111_run64 := by decide +kernel

private theorem box30300_6_gram111_run : box30300_6_gram107_right.bind (run row30300Orientation.signs 90 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba61936153619251425131405320312093b8b598b19896857465216575a4618498648164405150218196b28674a581959685b465746582652165b194619421948564a6549654a25491545042) = box30300_6_gram111_run64 :=
  run_from_eq row30300Orientation.signs 32 58 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba61936153619251425131405320312093b8b598b19896857465216575a4618498648164405150218196b28674a581959685b465746582652165b194619421948564a6549654a25491545042 box30300_6_gram111_run0_eq (run_from_eq row30300Orientation.signs 32 26 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba6193615361925142513140 box30300_6_gram111_run32_eq (box30300_6_gram111_run64_eq))

def box30300_6_gram111 : Tree 12 := .close 90 0x42737263426343924382635276b17130321074b95398319893b772b67096b37676a5b49571959685b385b26575a498647042973274329361536190514051321075ba74b963a8b59893b772b697b59685b385a365b26575a472a4986443926052534290425042a6b1ba61936153619251425131405320312093b8b598b19896857465216575a4618498648164405150218196b28674a581959685b465746582652165b194619421948564a6549654a25491545042
private theorem box30300_6_gram111_checked : box30300_6_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram107_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram111_run (by decide +kernel)

def box30300_6_gram107 : Tree 12 := .split 2 0x7465b165 4 5 (121024262486362) box30300_6_gram108 box30300_6_gram111
private theorem box30300_6_gram107_checked : box30300_6_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram107_run box30300_6_gram107_left_eq box30300_6_gram107_right_eq box30300_6_gram108_checked box30300_6_gram111_checked

def box30300_6_gram103 : Tree 12 := .split 1 0x9154 5 6 (63514175458026) box30300_6_gram104 box30300_6_gram107
private theorem box30300_6_gram103_checked : box30300_6_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram103_run box30300_6_gram103_left_eq box30300_6_gram103_right_eq box30300_6_gram104_checked box30300_6_gram107_checked

private def box30300_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram102_right.bind (run row30300Orientation.signs 20 0xa6b13140b19881656184405181959685b465b1658165b194619421948564a6549654a25491545042))).map Grid.toRows)
private def box30300_6_gram112_run0 : Option (Grid 12) := box30300_6_gram112_run0Rows.map Grid.ofRows
private theorem box30300_6_gram112_run0_eq : (box30300_6_gram102_right.bind (run row30300Orientation.signs 20 0xa6b13140b19881656184405181959685b465b1658165b194619421948564a6549654a25491545042)) = box30300_6_gram112_run0 := by decide +kernel

private theorem box30300_6_gram112_run : box30300_6_gram102_right.bind (run row30300Orientation.signs 20 0xa6b13140b19881656184405181959685b465b1658165b194619421948564a6549654a25491545042) = box30300_6_gram112_run0 :=
  box30300_6_gram112_run0_eq

private def box30300_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram112_run0 0 0 5 6 (63514175458026) false).map Grid.toRows)
private def box30300_6_gram112_left : Option (Grid 12) := box30300_6_gram112_leftRows.map Grid.ofRows
private theorem box30300_6_gram112_left_eq : splitChild? row30300Orientation.signs box30300_6_gram112_run0 0 0 5 6 (63514175458026) false = box30300_6_gram112_left := by decide +kernel

private def box30300_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram112_run0 0 0 5 6 (63514175458026) true).map Grid.toRows)
private def box30300_6_gram112_right : Option (Grid 12) := box30300_6_gram112_rightRows.map Grid.ofRows
private theorem box30300_6_gram112_right_eq : splitChild? row30300Orientation.signs box30300_6_gram112_run0 0 0 5 6 (63514175458026) true = box30300_6_gram112_right := by decide +kernel

private def box30300_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram112_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b3859285b865b2658165216575a472a461849864ba61536142513120b598b298b198968581652165618421849864534293b8428674a5968574658265816561848564))).map Grid.toRows)
private def box30300_6_gram113_run0 : Option (Grid 12) := box30300_6_gram113_run0Rows.map Grid.ofRows
private theorem box30300_6_gram113_run0_eq : (box30300_6_gram112_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b3859285b865b2658165216575a472a461849864ba61536142513120b598b298b198968581652165618421849864534293b8428674a5968574658265816561848564)) = box30300_6_gram113_run0 := by decide +kernel

private def box30300_6_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram113_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b385))).map Grid.toRows)
private def box30300_6_gram113_run32 : Option (Grid 12) := box30300_6_gram113_run32Rows.map Grid.ofRows
private theorem box30300_6_gram113_run32_eq : (box30300_6_gram113_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b385)) = box30300_6_gram113_run32 := by decide +kernel

private def box30300_6_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram113_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685))).map Grid.toRows)
private def box30300_6_gram113_run64 : Option (Grid 12) := box30300_6_gram113_run64Rows.map Grid.ofRows
private theorem box30300_6_gram113_run64_eq : (box30300_6_gram113_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685)) = box30300_6_gram113_run64 := by decide +kernel

private def box30300_6_gram113_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram113_run64.bind (run row30300Orientation.signs 3 0x321032983198))).map Grid.toRows)
private def box30300_6_gram113_run96 : Option (Grid 12) := box30300_6_gram113_run96Rows.map Grid.ofRows
private theorem box30300_6_gram113_run96_eq : (box30300_6_gram113_run64.bind (run row30300Orientation.signs 3 0x321032983198)) = box30300_6_gram113_run96 := by decide +kernel

private theorem box30300_6_gram113_run : box30300_6_gram112_left.bind (run row30300Orientation.signs 99 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b3859285b865b2658165216575a472a461849864ba61536142513120b598b298b198968581652165618421849864534293b8428674a5968574658265816561848564) = box30300_6_gram113_run96 :=
  run_from_eq row30300Orientation.signs 32 67 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b3859285b865b2658165216575a472a461849864ba61536142513120b598b298b198968581652165618421849864534293b8428674a5968574658265816561848564 box30300_6_gram113_run0_eq (run_from_eq row30300Orientation.signs 32 35 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b385 box30300_6_gram113_run32_eq (run_from_eq row30300Orientation.signs 32 3 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685 box30300_6_gram113_run64_eq (box30300_6_gram113_run96_eq)))

def box30300_6_gram113 : Tree 12 := .close 99 0x32103298319893b7b37676b5b38563859285b8659864758382737263973276b19361536171303120321075ba87b9b5985398b198319893b763b772b67196b37676a571959685b3859285b865b2658165216575a472a4618498645342704297327432ba619361536131204310321075ba74b9b598b19893b772b642b697b5b2a5b4959685b3859285b865b2658165216575a472a461849864ba61536142513120b598b298b198968581652165618421849864534293b8428674a5968574658265816561848564
private theorem box30300_6_gram113_checked : box30300_6_gram113.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram112_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram113_run (by decide +kernel)

private def box30300_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram112_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5b385928575a421849864856481645362534293613120321075ba93b863a8b598219854864286a376968592857465826581656194618498648564a6549654ba61))).map Grid.toRows)
private def box30300_6_gram114_run0 : Option (Grid 12) := box30300_6_gram114_run0Rows.map Grid.ofRows
private theorem box30300_6_gram114_run0_eq : (box30300_6_gram112_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b576b576a5b385928575a421849864856481645362534293613120321075ba93b863a8b598219854864286a376968592857465826581656194618498648564a6549654ba61)) = box30300_6_gram114_run0 := by decide +kernel

private def box30300_6_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram114_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b37697b576b576a5))).map Grid.toRows)
private def box30300_6_gram114_run32 : Option (Grid 12) := box30300_6_gram114_run32Rows.map Grid.ofRows
private theorem box30300_6_gram114_run32_eq : (box30300_6_gram114_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b37697b576b576a5)) = box30300_6_gram114_run32 := by decide +kernel

private theorem box30300_6_gram114_run : box30300_6_gram112_right.bind (run row30300Orientation.signs 40 0x32103298319893b7b37697b576b576a5b385928575a421849864856481645362534293613120321075ba93b863a8b598219854864286a376968592857465826581656194618498648564a6549654ba61) = box30300_6_gram114_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x32103298319893b7b37697b576b576a5b385928575a421849864856481645362534293613120321075ba93b863a8b598219854864286a376968592857465826581656194618498648564a6549654ba61 box30300_6_gram114_run0_eq (box30300_6_gram114_run32_eq)

def box30300_6_gram114 : Tree 12 := .close 40 0x32103298319893b7b37697b576b576a5b385928575a421849864856481645362534293613120321075ba93b863a8b598219854864286a376968592857465826581656194618498648564a6549654ba61
private theorem box30300_6_gram114_checked : box30300_6_gram114.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram112_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram114_run (by decide +kernel)

def box30300_6_gram112 : Tree 12 := .split 20 0xa6b13140b19881656184405181959685b465b1658165b194619421948564a6549654a25491545042 5 6 (63514175458026) box30300_6_gram113 box30300_6_gram114
private theorem box30300_6_gram112_checked : box30300_6_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram112_run box30300_6_gram112_left_eq box30300_6_gram112_right_eq box30300_6_gram113_checked box30300_6_gram114_checked

def box30300_6_gram102 : Tree 12 := .split 0 0x0 4 5 (128829503686215) box30300_6_gram103 box30300_6_gram112
theorem box30300_6_gram102_checked : box30300_6_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram92_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram102_run box30300_6_gram102_left_eq box30300_6_gram102_right_eq box30300_6_gram103_checked box30300_6_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
