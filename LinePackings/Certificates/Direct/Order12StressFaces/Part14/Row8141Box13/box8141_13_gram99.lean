module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram83_right.bind (run row8141Orientation.signs 18 0x96b776b1b194b470b098b0628062b071607190418041b19782b6b27676b1907140717031))).map Grid.toRows)
private def box8141_13_gram99_run0 : Option (Grid 12) := box8141_13_gram99_run0Rows.map Grid.ofRows
private theorem box8141_13_gram99_run0_eq : (box8141_13_gram83_right.bind (run row8141Orientation.signs 18 0x96b776b1b194b470b098b0628062b071607190418041b19782b6b27676b1907140717031)) = box8141_13_gram99_run0 := by decide +kernel

private theorem box8141_13_gram99_run : box8141_13_gram83_right.bind (run row8141Orientation.signs 18 0x96b776b1b194b470b098b0628062b071607190418041b19782b6b27676b1907140717031) = box8141_13_gram99_run0 :=
  box8141_13_gram99_run0_eq

private def box8141_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram99_run0 0 0 1 9 (133442757744844) false).map Grid.toRows)
private def box8141_13_gram99_left : Option (Grid 12) := box8141_13_gram99_leftRows.map Grid.ofRows
private theorem box8141_13_gram99_left_eq : splitChild? row8141Orientation.signs box8141_13_gram99_run0 0 0 1 9 (133442757744844) false = box8141_13_gram99_left := by decide +kernel

private def box8141_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram99_run0 0 0 1 9 (133442757744844) true).map Grid.toRows)
private def box8141_13_gram99_right : Option (Grid 12) := box8141_13_gram99_rightRows.map Grid.ofRows
private theorem box8141_13_gram99_right_eq : splitChild? row8141Orientation.signs box8141_13_gram99_run0 0 0 1 9 (133442757744844) true = box8141_13_gram99_right := by decide +kernel

private def box8141_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram99_left.bind (run row8141Orientation.signs 19 0xb071b194b471b194b471b194b49696b776b1619496b7b19476b1b496619496b776b1b1946194))).map Grid.toRows)
private def box8141_13_gram100_run0 : Option (Grid 12) := box8141_13_gram100_run0Rows.map Grid.ofRows
private theorem box8141_13_gram100_run0_eq : (box8141_13_gram99_left.bind (run row8141Orientation.signs 19 0xb071b194b471b194b471b194b49696b776b1619496b7b19476b1b496619496b776b1b1946194)) = box8141_13_gram100_run0 := by decide +kernel

private theorem box8141_13_gram100_run : box8141_13_gram99_left.bind (run row8141Orientation.signs 19 0xb071b194b471b194b471b194b49696b776b1619496b7b19476b1b496619496b776b1b1946194) = box8141_13_gram100_run0 :=
  box8141_13_gram100_run0_eq

private def box8141_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram100_run0 0 0 1 7 (69519309780497) false).map Grid.toRows)
private def box8141_13_gram100_left : Option (Grid 12) := box8141_13_gram100_leftRows.map Grid.ofRows
private theorem box8141_13_gram100_left_eq : splitChild? row8141Orientation.signs box8141_13_gram100_run0 0 0 1 7 (69519309780497) false = box8141_13_gram100_left := by decide +kernel

private def box8141_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram100_run0 0 0 1 7 (69519309780497) true).map Grid.toRows)
private def box8141_13_gram100_right : Option (Grid 12) := box8141_13_gram100_rightRows.map Grid.ofRows
private theorem box8141_13_gram100_right_eq : splitChild? row8141Orientation.signs box8141_13_gram100_run0 0 0 1 7 (69519309780497) true = box8141_13_gram100_right := by decide +kernel

private def box8141_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram100_left.bind (run row8141Orientation.signs 12 0x96b7819676b151b896b7b194b17376b1b47140717031b370))).map Grid.toRows)
private def box8141_13_gram101_run0 : Option (Grid 12) := box8141_13_gram101_run0Rows.map Grid.ofRows
private theorem box8141_13_gram101_run0_eq : (box8141_13_gram100_left.bind (run row8141Orientation.signs 12 0x96b7819676b151b896b7b194b17376b1b47140717031b370)) = box8141_13_gram101_run0 := by decide +kernel

private theorem box8141_13_gram101_run : box8141_13_gram100_left.bind (run row8141Orientation.signs 12 0x96b7819676b151b896b7b194b17376b1b47140717031b370) = box8141_13_gram101_run0 :=
  box8141_13_gram101_run0_eq

private def box8141_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram101_run0 0 0 1 9 (128493092211449) false).map Grid.toRows)
private def box8141_13_gram101_left : Option (Grid 12) := box8141_13_gram101_leftRows.map Grid.ofRows
private theorem box8141_13_gram101_left_eq : splitChild? row8141Orientation.signs box8141_13_gram101_run0 0 0 1 9 (128493092211449) false = box8141_13_gram101_left := by decide +kernel

private def box8141_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram101_run0 0 0 1 9 (128493092211449) true).map Grid.toRows)
private def box8141_13_gram101_right : Option (Grid 12) := box8141_13_gram101_rightRows.map Grid.ofRows
private theorem box8141_13_gram101_right_eq : splitChild? row8141Orientation.signs box8141_13_gram101_run0 0 0 1 9 (128493092211449) true = box8141_13_gram101_right := by decide +kernel

private def box8141_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram101_left.bind (run row8141Orientation.signs 32 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098a48772b6b276a1b5b2a5a2856194986487648062506276b17240519896b790b78276a1846174607498648764816476b1b07140717240b1976194967474918091))).map Grid.toRows)
private def box8141_13_gram102_run0 : Option (Grid 12) := box8141_13_gram102_run0Rows.map Grid.ofRows
private theorem box8141_13_gram102_run0_eq : (box8141_13_gram101_left.bind (run row8141Orientation.signs 32 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098a48772b6b276a1b5b2a5a2856194986487648062506276b17240519896b790b78276a1846174607498648764816476b1b07140717240b1976194967474918091)) = box8141_13_gram102_run0 := by decide +kernel

private def box8141_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram102_run0.bind (run row8141Orientation.signs 21 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098))).map Grid.toRows)
private def box8141_13_gram102_run32 : Option (Grid 12) := box8141_13_gram102_run32Rows.map Grid.ofRows
private theorem box8141_13_gram102_run32_eq : (box8141_13_gram102_run0.bind (run row8141Orientation.signs 21 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098)) = box8141_13_gram102_run32 := by decide +kernel

private theorem box8141_13_gram102_run : box8141_13_gram101_left.bind (run row8141Orientation.signs 53 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098a48772b6b276a1b5b2a5a2856194986487648062506276b17240519896b790b78276a1846174607498648764816476b1b07140717240b1976194967474918091) = box8141_13_gram102_run32 :=
  run_from_eq row8141Orientation.signs 32 21 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098a48772b6b276a1b5b2a5a2856194986487648062506276b17240519896b790b78276a1846174607498648764816476b1b07140717240b1976194967474918091 box8141_13_gram102_run0_eq (box8141_13_gram102_run32_eq)

def box8141_13_gram102 : Tree 12 := .close 53 0x40a7a486a684a052a671a271a4702170a1b872b6a486b2a5a684a1848164a05276b1a2b1a67121705098a48772b6b276a1b5b2a5a2856194986487648062506276b17240519896b790b78276a1846174607498648764816476b1b07140717240b1976194967474918091
private theorem box8141_13_gram102_checked : box8141_13_gram102.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram102_run (by decide +kernel)

private def box8141_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram101_right.bind (run row8141Orientation.signs 19 0x519872b6b2a5a285816482b6b27661949864724096b776b1407151b8b197b1949674b4917491))).map Grid.toRows)
private def box8141_13_gram103_run0 : Option (Grid 12) := box8141_13_gram103_run0Rows.map Grid.ofRows
private theorem box8141_13_gram103_run0_eq : (box8141_13_gram101_right.bind (run row8141Orientation.signs 19 0x519872b6b2a5a285816482b6b27661949864724096b776b1407151b8b197b1949674b4917491)) = box8141_13_gram103_run0 := by decide +kernel

private theorem box8141_13_gram103_run : box8141_13_gram101_right.bind (run row8141Orientation.signs 19 0x519872b6b2a5a285816482b6b27661949864724096b776b1407151b8b197b1949674b4917491) = box8141_13_gram103_run0 :=
  box8141_13_gram103_run0_eq

private def box8141_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram103_run0 0 0 1 7 (66530951374913) false).map Grid.toRows)
private def box8141_13_gram103_left : Option (Grid 12) := box8141_13_gram103_leftRows.map Grid.ofRows
private theorem box8141_13_gram103_left_eq : splitChild? row8141Orientation.signs box8141_13_gram103_run0 0 0 1 7 (66530951374913) false = box8141_13_gram103_left := by decide +kernel

private def box8141_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram103_run0 0 0 1 7 (66530951374913) true).map Grid.toRows)
private def box8141_13_gram103_right : Option (Grid 12) := box8141_13_gram103_rightRows.map Grid.ofRows
private theorem box8141_13_gram103_right_eq : splitChild? row8141Orientation.signs box8141_13_gram103_run0 0 0 1 7 (66530951374913) true = box8141_13_gram103_right := by decide +kernel

private def box8141_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram103_left.bind (run row8141Orientation.signs 32 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a07351b2506276b1a2716071217096b772b6b276a1b5b2a5619476b1a27151902170724050b896b790b7b197a1b5a374506276b174918091b0719071607140717031))).map Grid.toRows)
private def box8141_13_gram104_run0 : Option (Grid 12) := box8141_13_gram104_run0Rows.map Grid.ofRows
private theorem box8141_13_gram104_run0_eq : (box8141_13_gram103_left.bind (run row8141Orientation.signs 32 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a07351b2506276b1a2716071217096b772b6b276a1b5b2a5619476b1a27151902170724050b896b790b7b197a1b5a374506276b174918091b0719071607140717031)) = box8141_13_gram104_run0 := by decide +kernel

private def box8141_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram104_run0.bind (run row8141Orientation.signs 32 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a073))).map Grid.toRows)
private def box8141_13_gram104_run32 : Option (Grid 12) := box8141_13_gram104_run32Rows.map Grid.ofRows
private theorem box8141_13_gram104_run32_eq : (box8141_13_gram104_run0.bind (run row8141Orientation.signs 32 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a073)) = box8141_13_gram104_run32 := by decide +kernel

private def box8141_13_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram104_run32.bind (run row8141Orientation.signs 10 0xa084a062a671a271807160714071a62187a0a480))).map Grid.toRows)
private def box8141_13_gram104_run64 : Option (Grid 12) := box8141_13_gram104_run64Rows.map Grid.ofRows
private theorem box8141_13_gram104_run64_eq : (box8141_13_gram104_run32.bind (run row8141Orientation.signs 10 0xa084a062a671a271807160714071a62187a0a480)) = box8141_13_gram104_run64 := by decide +kernel

private theorem box8141_13_gram104_run : box8141_13_gram103_left.bind (run row8141Orientation.signs 74 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a07351b2506276b1a2716071217096b772b6b276a1b5b2a5619476b1a27151902170724050b896b790b7b197a1b5a374506276b174918091b0719071607140717031) = box8141_13_gram104_run64 :=
  run_from_eq row8141Orientation.signs 32 42 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a07351b2506276b1a2716071217096b772b6b276a1b5b2a5619476b1a27151902170724050b896b790b7b197a1b5a374506276b174918091b0719071607140717031 box8141_13_gram104_run0_eq (run_from_eq row8141Orientation.signs 32 10 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a073 box8141_13_gram104_run32_eq (box8141_13_gram104_run64_eq))

def box8141_13_gram104 : Tree 12 := .close 74 0xa084a062a671a271807160714071a62187a0a480a470a170817021708740a1b874a880a772b6a2b5b2a5a6848764a05276b15091ba71a471a271a07140712170a1b874a872b6a1b5b2a56194a18487648164a07351b2506276b1a2716071217096b772b6b276a1b5b2a5619476b1a27151902170724050b896b790b7b197a1b5a374506276b174918091b0719071607140717031
private theorem box8141_13_gram104_checked : box8141_13_gram104.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram104_run (by decide +kernel)

private def box8141_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram103_right.bind (run row8141Orientation.signs 27 0x219551b2b261217072b6b2a5a2712170a1b572959243437172403240752051b850b893b7b19774918091b37193714371b07140717031))).map Grid.toRows)
private def box8141_13_gram105_run0 : Option (Grid 12) := box8141_13_gram105_run0Rows.map Grid.ofRows
private theorem box8141_13_gram105_run0_eq : (box8141_13_gram103_right.bind (run row8141Orientation.signs 27 0x219551b2b261217072b6b2a5a2712170a1b572959243437172403240752051b850b893b7b19774918091b37193714371b07140717031)) = box8141_13_gram105_run0 := by decide +kernel

private theorem box8141_13_gram105_run : box8141_13_gram103_right.bind (run row8141Orientation.signs 27 0x219551b2b261217072b6b2a5a2712170a1b572959243437172403240752051b850b893b7b19774918091b37193714371b07140717031) = box8141_13_gram105_run0 :=
  box8141_13_gram105_run0_eq

def box8141_13_gram105 : Tree 12 := .close 27 0x219551b2b261217072b6b2a5a2712170a1b572959243437172403240752051b850b893b7b19774918091b37193714371b07140717031
private theorem box8141_13_gram105_checked : box8141_13_gram105.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram105_run (by decide +kernel)

def box8141_13_gram103 : Tree 12 := .split 19 0x519872b6b2a5a285816482b6b27661949864724096b776b1407151b8b197b1949674b4917491 1 7 (66530951374913) box8141_13_gram104 box8141_13_gram105
private theorem box8141_13_gram103_checked : box8141_13_gram103.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram103_run box8141_13_gram103_left_eq box8141_13_gram103_right_eq box8141_13_gram104_checked box8141_13_gram105_checked

def box8141_13_gram101 : Tree 12 := .split 12 0x96b7819676b151b896b7b194b17376b1b47140717031b370 1 9 (128493092211449) box8141_13_gram102 box8141_13_gram103
private theorem box8141_13_gram101_checked : box8141_13_gram101.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram101_run box8141_13_gram101_left_eq box8141_13_gram101_right_eq box8141_13_gram102_checked box8141_13_gram103_checked

private def box8141_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram100_right.bind (run row8141Orientation.signs 4 0x90b7b19781967031))).map Grid.toRows)
private def box8141_13_gram106_run0 : Option (Grid 12) := box8141_13_gram106_run0Rows.map Grid.ofRows
private theorem box8141_13_gram106_run0_eq : (box8141_13_gram100_right.bind (run row8141Orientation.signs 4 0x90b7b19781967031)) = box8141_13_gram106_run0 := by decide +kernel

private theorem box8141_13_gram106_run : box8141_13_gram100_right.bind (run row8141Orientation.signs 4 0x90b7b19781967031) = box8141_13_gram106_run0 :=
  box8141_13_gram106_run0_eq

private def box8141_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram106_run0 0 0 1 9 (128493092211449) false).map Grid.toRows)
private def box8141_13_gram106_left : Option (Grid 12) := box8141_13_gram106_leftRows.map Grid.ofRows
private theorem box8141_13_gram106_left_eq : splitChild? row8141Orientation.signs box8141_13_gram106_run0 0 0 1 9 (128493092211449) false = box8141_13_gram106_left := by decide +kernel

private def box8141_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram106_run0 0 0 1 9 (128493092211449) true).map Grid.toRows)
private def box8141_13_gram106_right : Option (Grid 12) := box8141_13_gram106_rightRows.map Grid.ofRows
private theorem box8141_13_gram106_right_eq : splitChild? row8141Orientation.signs box8141_13_gram106_run0 0 0 1 9 (128493092211449) true = box8141_13_gram106_right := by decide +kernel

private def box8141_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram106_left.bind (run row8141Orientation.signs 5 0x72404071b1946194b491))).map Grid.toRows)
private def box8141_13_gram107_run0 : Option (Grid 12) := box8141_13_gram107_run0Rows.map Grid.ofRows
private theorem box8141_13_gram107_run0_eq : (box8141_13_gram106_left.bind (run row8141Orientation.signs 5 0x72404071b1946194b491)) = box8141_13_gram107_run0 := by decide +kernel

private theorem box8141_13_gram107_run : box8141_13_gram106_left.bind (run row8141Orientation.signs 5 0x72404071b1946194b491) = box8141_13_gram107_run0 :=
  box8141_13_gram107_run0_eq

private def box8141_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram107_run0 0 0 1 7 (72507668186080) false).map Grid.toRows)
private def box8141_13_gram107_left : Option (Grid 12) := box8141_13_gram107_leftRows.map Grid.ofRows
private theorem box8141_13_gram107_left_eq : splitChild? row8141Orientation.signs box8141_13_gram107_run0 0 0 1 7 (72507668186080) false = box8141_13_gram107_left := by decide +kernel

private def box8141_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram107_run0 0 0 1 7 (72507668186080) true).map Grid.toRows)
private def box8141_13_gram107_right : Option (Grid 12) := box8141_13_gram107_rightRows.map Grid.ofRows
private theorem box8141_13_gram107_right_eq : splitChild? row8141Orientation.signs box8141_13_gram107_run0 0 0 1 7 (72507668186080) true = box8141_13_gram107_right := by decide +kernel

private def box8141_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram107_left.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a2712170519896b772b6a1b5b2a5a2859864816476b15190724096b782b6b2766194506276b1607140719041724051b850b896b7b197967476b174918091b071907140717031))).map Grid.toRows)
private def box8141_13_gram108_run0 : Option (Grid 12) := box8141_13_gram108_run0Rows.map Grid.ofRows
private theorem box8141_13_gram108_run0_eq : (box8141_13_gram107_left.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a2712170519896b772b6a1b5b2a5a2859864816476b15190724096b782b6b2766194506276b1607140719041724051b850b896b7b197967476b174918091b071907140717031)) = box8141_13_gram108_run0 := by decide +kernel

private def box8141_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram108_run0.bind (run row8141Orientation.signs 22 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a27121705198))).map Grid.toRows)
private def box8141_13_gram108_run32 : Option (Grid 12) := box8141_13_gram108_run32Rows.map Grid.ofRows
private theorem box8141_13_gram108_run32_eq : (box8141_13_gram108_run0.bind (run row8141Orientation.signs 22 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a27121705198)) = box8141_13_gram108_run32 := by decide +kernel

private theorem box8141_13_gram108_run : box8141_13_gram107_left.bind (run row8141Orientation.signs 54 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a2712170519896b772b6a1b5b2a5a2859864816476b15190724096b782b6b2766194506276b1607140719041724051b850b896b7b197967476b174918091b071907140717031) = box8141_13_gram108_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a2712170519896b772b6a1b5b2a5a2859864816476b15190724096b782b6b2766194506276b1607140719041724051b850b896b7b197967476b174918091b071907140717031 box8141_13_gram108_run0_eq (box8141_13_gram108_run32_eq)

def box8141_13_gram108 : Tree 12 := .close 54 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a2712170519872b6a1b5b2a59864a2712170519896b772b6a1b5b2a5a2859864816476b15190724096b782b6b2766194506276b1607140719041724051b850b896b7b197967476b174918091b071907140717031
private theorem box8141_13_gram108_checked : box8141_13_gram108.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram108_run (by decide +kernel)

private def box8141_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram107_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a5a2854071519051b850b890b7b19782b6b27676b174918091b07190717031))).map Grid.toRows)
private def box8141_13_gram109_run0 : Option (Grid 12) := box8141_13_gram109_run0Rows.map Grid.ofRows
private theorem box8141_13_gram109_run0_eq : (box8141_13_gram107_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a5a2854071519051b850b890b7b19782b6b27676b174918091b07190717031)) = box8141_13_gram109_run0 := by decide +kernel

private def box8141_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram109_run0.bind (run row8141Orientation.signs 4 0x721072b6b2a52195))).map Grid.toRows)
private def box8141_13_gram109_run32 : Option (Grid 12) := box8141_13_gram109_run32Rows.map Grid.ofRows
private theorem box8141_13_gram109_run32_eq : (box8141_13_gram109_run0.bind (run row8141Orientation.signs 4 0x721072b6b2a52195)) = box8141_13_gram109_run32 := by decide +kernel

private theorem box8141_13_gram109_run : box8141_13_gram107_right.bind (run row8141Orientation.signs 36 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a5a2854071519051b850b890b7b19782b6b27676b174918091b07190717031) = box8141_13_gram109_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a5a2854071519051b850b890b7b19782b6b27676b174918091b07190717031 box8141_13_gram109_run0_eq (box8141_13_gram109_run32_eq)

def box8141_13_gram109 : Tree 12 := .close 36 0x721072b6b2a5219551b2a271b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a5a2854071519051b850b890b7b19782b6b27676b174918091b07190717031
private theorem box8141_13_gram109_checked : box8141_13_gram109.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram109_run (by decide +kernel)

def box8141_13_gram107 : Tree 12 := .split 5 0x72404071b1946194b491 1 7 (72507668186080) box8141_13_gram108 box8141_13_gram109
private theorem box8141_13_gram107_checked : box8141_13_gram107.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram107_run box8141_13_gram107_left_eq box8141_13_gram107_right_eq box8141_13_gram108_checked box8141_13_gram109_checked

private def box8141_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram106_right.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a295a2439243a971a471a3713240a1b8a1b543714071519081b951b850b8b197b097b194b4917491809193719071))).map Grid.toRows)
private def box8141_13_gram110_run0 : Option (Grid 12) := box8141_13_gram110_run0Rows.map Grid.ofRows
private theorem box8141_13_gram110_run0_eq : (box8141_13_gram106_right.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a295a2439243a971a471a3713240a1b8a1b543714071519081b951b850b8b197b097b194b4917491809193719071)) = box8141_13_gram110_run0 := by decide +kernel

private theorem box8141_13_gram110_run : box8141_13_gram106_right.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a295a2439243a971a471a3713240a1b8a1b543714071519081b951b850b8b197b097b194b4917491809193719071) = box8141_13_gram110_run0 :=
  box8141_13_gram110_run0_eq

def box8141_13_gram110 : Tree 12 := .close 27 0x721072b621b6b2a5a295a2439243a971a471a3713240a1b8a1b543714071519081b951b850b8b197b097b194b4917491809193719071
private theorem box8141_13_gram110_checked : box8141_13_gram110.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram110_run (by decide +kernel)

def box8141_13_gram106 : Tree 12 := .split 4 0x90b7b19781967031 1 9 (128493092211449) box8141_13_gram107 box8141_13_gram110
private theorem box8141_13_gram106_checked : box8141_13_gram106.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram106_run box8141_13_gram106_left_eq box8141_13_gram106_right_eq box8141_13_gram107_checked box8141_13_gram110_checked

def box8141_13_gram100 : Tree 12 := .split 19 0xb071b194b471b194b471b194b49696b776b1619496b7b19476b1b496619496b776b1b1946194 1 7 (69519309780497) box8141_13_gram101 box8141_13_gram106
private theorem box8141_13_gram100_checked : box8141_13_gram100.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram100_run box8141_13_gram100_left_eq box8141_13_gram100_right_eq box8141_13_gram101_checked box8141_13_gram106_checked

private def box8141_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram99_right.bind (run row8141Orientation.signs 5 0xb194b4708197b0979071))).map Grid.toRows)
private def box8141_13_gram111_run0 : Option (Grid 12) := box8141_13_gram111_run0Rows.map Grid.ofRows
private theorem box8141_13_gram111_run0_eq : (box8141_13_gram99_right.bind (run row8141Orientation.signs 5 0xb194b4708197b0979071)) = box8141_13_gram111_run0 := by decide +kernel

private theorem box8141_13_gram111_run : box8141_13_gram99_right.bind (run row8141Orientation.signs 5 0xb194b4708197b0979071) = box8141_13_gram111_run0 :=
  box8141_13_gram111_run0_eq

private def box8141_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram111_run0 0 0 1 7 (69519309780497) false).map Grid.toRows)
private def box8141_13_gram111_left : Option (Grid 12) := box8141_13_gram111_leftRows.map Grid.ofRows
private theorem box8141_13_gram111_left_eq : splitChild? row8141Orientation.signs box8141_13_gram111_run0 0 0 1 7 (69519309780497) false = box8141_13_gram111_left := by decide +kernel

private def box8141_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram111_run0 0 0 1 7 (69519309780497) true).map Grid.toRows)
private def box8141_13_gram111_right : Option (Grid 12) := box8141_13_gram111_rightRows.map Grid.ofRows
private theorem box8141_13_gram111_right_eq : splitChild? row8141Orientation.signs box8141_13_gram111_run0 0 0 1 7 (69519309780497) true = box8141_13_gram111_right := by decide +kernel

private def box8141_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram111_left.bind (run row8141Orientation.signs 32 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a28561949243506276b1607151907240324096b782b6b276619476b1b49150914371b07140715190724051b850b896b790b7b19776b1749180919371b071907140717031))).map Grid.toRows)
private def box8141_13_gram112_run0 : Option (Grid 12) := box8141_13_gram112_run0Rows.map Grid.ofRows
private theorem box8141_13_gram112_run0_eq : (box8141_13_gram111_left.bind (run row8141Orientation.signs 32 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a28561949243506276b1607151907240324096b782b6b276619476b1b49150914371b07140715190724051b850b896b790b7b19776b1749180919371b071907140717031)) = box8141_13_gram112_run0 := by decide +kernel

private def box8141_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram112_run0.bind (run row8141Orientation.signs 32 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a2856194))).map Grid.toRows)
private def box8141_13_gram112_run32 : Option (Grid 12) := box8141_13_gram112_run32Rows.map Grid.ofRows
private theorem box8141_13_gram112_run32_eq : (box8141_13_gram112_run0.bind (run row8141Orientation.signs 32 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a2856194)) = box8141_13_gram112_run32 := by decide +kernel

private def box8141_13_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram112_run32.bind (run row8141Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box8141_13_gram112_run64 : Option (Grid 12) := box8141_13_gram112_run64Rows.map Grid.ofRows
private theorem box8141_13_gram112_run64_eq : (box8141_13_gram112_run32.bind (run row8141Orientation.signs 2 0x91529251)) = box8141_13_gram112_run64 := by decide +kernel

private theorem box8141_13_gram112_run : box8141_13_gram111_left.bind (run row8141Orientation.signs 66 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a28561949243506276b1607151907240324096b782b6b276619476b1b49150914371b07140715190724051b850b896b790b7b19776b1749180919371b071907140717031) = box8141_13_gram112_run64 :=
  run_from_eq row8141Orientation.signs 32 34 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a28561949243506276b1607151907240324096b782b6b276619476b1b49150914371b07140715190724051b850b896b790b7b19776b1749180919371b071907140717031 box8141_13_gram112_run0_eq (run_from_eq row8141Orientation.signs 32 2 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a2856194 box8141_13_gram112_run32_eq (box8141_13_gram112_run64_eq))

def box8141_13_gram112 : Tree 12 := .close 66 0x91529251924151902170721090b772b642b6b2a5219551b250b25062b052a2716071b2615190217072b6b2a5506276b15091a27160715190217072b6a1b5b2a5a28561949243506276b1607151907240324096b782b6b276619476b1b49150914371b07140715190724051b850b896b790b7b19776b1749180919371b071907140717031
private theorem box8141_13_gram112_checked : box8141_13_gram112.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram112_run (by decide +kernel)

private def box8141_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram111_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram113_run0 : Option (Grid 12) := box8141_13_gram113_run0Rows.map Grid.ofRows
private theorem box8141_13_gram113_run0_eq : (box8141_13_gram111_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram113_run0 := by decide +kernel

private theorem box8141_13_gram113_run : box8141_13_gram111_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram113_run0 :=
  box8141_13_gram113_run0_eq

def box8141_13_gram113 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram113_checked : box8141_13_gram113.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram113_run (by decide +kernel)

def box8141_13_gram111 : Tree 12 := .split 5 0xb194b4708197b0979071 1 7 (69519309780497) box8141_13_gram112 box8141_13_gram113
private theorem box8141_13_gram111_checked : box8141_13_gram111.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram111_run box8141_13_gram111_left_eq box8141_13_gram111_right_eq box8141_13_gram112_checked box8141_13_gram113_checked

def box8141_13_gram99 : Tree 12 := .split 18 0x96b776b1b194b470b098b0628062b071607190418041b19782b6b27676b1907140717031 1 9 (133442757744844) box8141_13_gram100 box8141_13_gram111
theorem box8141_13_gram99_checked : box8141_13_gram99.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram99_run box8141_13_gram99_left_eq box8141_13_gram99_right_eq box8141_13_gram100_checked box8141_13_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
