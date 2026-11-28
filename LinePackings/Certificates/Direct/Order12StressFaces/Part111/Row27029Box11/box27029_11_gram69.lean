module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_11_gram69_run : box27029_11_gram61_right.bind (run row27029Orientation.signs 0 0x0) = box27029_11_gram61_right :=
  run_from_zero row27029Orientation.signs 0 box27029_11_gram61_right

private def box27029_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram61_right 0 0 1 11 (144977079463405) false).map Grid.toRows)
private def box27029_11_gram69_left : Option (Grid 12) := box27029_11_gram69_leftRows.map Grid.ofRows
private theorem box27029_11_gram69_left_eq : splitChild? row27029Orientation.signs box27029_11_gram61_right 0 0 1 11 (144977079463405) false = box27029_11_gram69_left := by decide +kernel

private def box27029_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram61_right 0 0 1 11 (144977079463405) true).map Grid.toRows)
private def box27029_11_gram69_right : Option (Grid 12) := box27029_11_gram69_rightRows.map Grid.ofRows
private theorem box27029_11_gram69_right_eq : splitChild? row27029Orientation.signs box27029_11_gram61_right 0 0 1 11 (144977079463405) true = box27029_11_gram69_right := by decide +kernel

private def box27029_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram69_left.bind (run row27029Orientation.signs 8 0xb45154104210b05350b1a1b5b053b031))).map Grid.toRows)
private def box27029_11_gram70_run0 : Option (Grid 12) := box27029_11_gram70_run0Rows.map Grid.ofRows
private theorem box27029_11_gram70_run0_eq : (box27029_11_gram69_left.bind (run row27029Orientation.signs 8 0xb45154104210b05350b1a1b5b053b031)) = box27029_11_gram70_run0 := by decide +kernel

private theorem box27029_11_gram70_run : box27029_11_gram69_left.bind (run row27029Orientation.signs 8 0xb45154104210b05350b1a1b5b053b031) = box27029_11_gram70_run0 :=
  box27029_11_gram70_run0_eq

private def box27029_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram70_run0 0 0 3 11 (-38048662328463) false).map Grid.toRows)
private def box27029_11_gram70_left : Option (Grid 12) := box27029_11_gram70_leftRows.map Grid.ofRows
private theorem box27029_11_gram70_left_eq : splitChild? row27029Orientation.signs box27029_11_gram70_run0 0 0 3 11 (-38048662328463) false = box27029_11_gram70_left := by decide +kernel

private def box27029_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram70_run0 0 0 3 11 (-38048662328463) true).map Grid.toRows)
private def box27029_11_gram70_right : Option (Grid 12) := box27029_11_gram70_rightRows.map Grid.ofRows
private theorem box27029_11_gram70_right_eq : splitChild? row27029Orientation.signs box27029_11_gram70_run0 0 0 3 11 (-38048662328463) true = box27029_11_gram70_right := by decide +kernel

private def box27029_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram70_left.bind (run row27029Orientation.signs 3 0xb410a3b8b031))).map Grid.toRows)
private def box27029_11_gram71_run0 : Option (Grid 12) := box27029_11_gram71_run0Rows.map Grid.ofRows
private theorem box27029_11_gram71_run0_eq : (box27029_11_gram70_left.bind (run row27029Orientation.signs 3 0xb410a3b8b031)) = box27029_11_gram71_run0 := by decide +kernel

private theorem box27029_11_gram71_run : box27029_11_gram70_left.bind (run row27029Orientation.signs 3 0xb410a3b8b031) = box27029_11_gram71_run0 :=
  box27029_11_gram71_run0_eq

private def box27029_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram71_run0 0 0 1 11 (134436407037021) false).map Grid.toRows)
private def box27029_11_gram71_left : Option (Grid 12) := box27029_11_gram71_leftRows.map Grid.ofRows
private theorem box27029_11_gram71_left_eq : splitChild? row27029Orientation.signs box27029_11_gram71_run0 0 0 1 11 (134436407037021) false = box27029_11_gram71_left := by decide +kernel

private def box27029_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram71_run0 0 0 1 11 (134436407037021) true).map Grid.toRows)
private def box27029_11_gram71_right : Option (Grid 12) := box27029_11_gram71_rightRows.map Grid.ofRows
private theorem box27029_11_gram71_right_eq : splitChild? row27029Orientation.signs box27029_11_gram71_run0 0 0 1 11 (134436407037021) true = box27029_11_gram71_right := by decide +kernel

private def box27029_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram71_left.bind (run row27029Orientation.signs 32 0x73a563b4a3b1a17221808271218064a9a3b4a25385b1827185212180a4b8a3b5ba75b78182712180a3b482b3b253814380433250a4b865a784b376b153b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram72_run0 : Option (Grid 12) := box27029_11_gram72_run0Rows.map Grid.ofRows
private theorem box27029_11_gram72_run0_eq : (box27029_11_gram71_left.bind (run row27029Orientation.signs 32 0x73a563b4a3b1a17221808271218064a9a3b4a25385b1827185212180a4b8a3b5ba75b78182712180a3b482b3b253814380433250a4b865a784b376b153b150b1b431b031)) = box27029_11_gram72_run0 := by decide +kernel

private def box27029_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram72_run0.bind (run row27029Orientation.signs 2 0x73a563b4))).map Grid.toRows)
private def box27029_11_gram72_run32 : Option (Grid 12) := box27029_11_gram72_run32Rows.map Grid.ofRows
private theorem box27029_11_gram72_run32_eq : (box27029_11_gram72_run0.bind (run row27029Orientation.signs 2 0x73a563b4)) = box27029_11_gram72_run32 := by decide +kernel

private theorem box27029_11_gram72_run : box27029_11_gram71_left.bind (run row27029Orientation.signs 34 0x73a563b4a3b1a17221808271218064a9a3b4a25385b1827185212180a4b8a3b5ba75b78182712180a3b482b3b253814380433250a4b865a784b376b153b150b1b431b031) = box27029_11_gram72_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x73a563b4a3b1a17221808271218064a9a3b4a25385b1827185212180a4b8a3b5ba75b78182712180a3b482b3b253814380433250a4b865a784b376b153b150b1b431b031 box27029_11_gram72_run0_eq (box27029_11_gram72_run32_eq)

private def box27029_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram72_run32 0 0 3 11 (-44325008290146) false).map Grid.toRows)
private def box27029_11_gram72_left : Option (Grid 12) := box27029_11_gram72_leftRows.map Grid.ofRows
private theorem box27029_11_gram72_left_eq : splitChild? row27029Orientation.signs box27029_11_gram72_run32 0 0 3 11 (-44325008290146) false = box27029_11_gram72_left := by decide +kernel

private def box27029_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram72_run32 0 0 3 11 (-44325008290146) true).map Grid.toRows)
private def box27029_11_gram72_right : Option (Grid 12) := box27029_11_gram72_rightRows.map Grid.ofRows
private theorem box27029_11_gram72_right_eq : splitChild? row27029Orientation.signs box27029_11_gram72_run32 0 0 3 11 (-44325008290146) true = box27029_11_gram72_right := by decide +kernel

private def box27029_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram72_left.bind (run row27029Orientation.signs 27 0x914393529152925193419521218092b69265b9a495a491a4a4b3ba53b25380433250a3b8a875a3b485b384b354b353b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram73_run0 : Option (Grid 12) := box27029_11_gram73_run0Rows.map Grid.ofRows
private theorem box27029_11_gram73_run0_eq : (box27029_11_gram72_left.bind (run row27029Orientation.signs 27 0x914393529152925193419521218092b69265b9a495a491a4a4b3ba53b25380433250a3b8a875a3b485b384b354b353b150b1b431b031)) = box27029_11_gram73_run0 := by decide +kernel

private theorem box27029_11_gram73_run : box27029_11_gram72_left.bind (run row27029Orientation.signs 27 0x914393529152925193419521218092b69265b9a495a491a4a4b3ba53b25380433250a3b8a875a3b485b384b354b353b150b1b431b031) = box27029_11_gram73_run0 :=
  box27029_11_gram73_run0_eq

def box27029_11_gram73 : Tree 12 := .close 27 0x914393529152925193419521218092b69265b9a495a491a4a4b3ba53b25380433250a3b8a875a3b485b384b354b353b150b1b431b031
private theorem box27029_11_gram73_checked : box27029_11_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram73_run (by decide +kernel)

private def box27029_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram72_right.bind (run row27029Orientation.signs 26 0x642064a942b660b4a694a6b3a4b3ba53b253423164b0635064a9a4b8a3b8a385a875a6b385b365b36372a3b153b160b1b431b031))).map Grid.toRows)
private def box27029_11_gram74_run0 : Option (Grid 12) := box27029_11_gram74_run0Rows.map Grid.ofRows
private theorem box27029_11_gram74_run0_eq : (box27029_11_gram72_right.bind (run row27029Orientation.signs 26 0x642064a942b660b4a694a6b3a4b3ba53b253423164b0635064a9a4b8a3b8a385a875a6b385b365b36372a3b153b160b1b431b031)) = box27029_11_gram74_run0 := by decide +kernel

private theorem box27029_11_gram74_run : box27029_11_gram72_right.bind (run row27029Orientation.signs 26 0x642064a942b660b4a694a6b3a4b3ba53b253423164b0635064a9a4b8a3b8a385a875a6b385b365b36372a3b153b160b1b431b031) = box27029_11_gram74_run0 :=
  box27029_11_gram74_run0_eq

def box27029_11_gram74 : Tree 12 := .close 26 0x642064a942b660b4a694a6b3a4b3ba53b253423164b0635064a9a4b8a3b8a385a875a6b385b365b36372a3b153b160b1b431b031
private theorem box27029_11_gram74_checked : box27029_11_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram74_run (by decide +kernel)

def box27029_11_gram72 : Tree 12 := .split 34 0x73a563b4a3b1a17221808271218064a9a3b4a25385b1827185212180a4b8a3b5ba75b78182712180a3b482b3b253814380433250a4b865a784b376b153b150b1b431b031 3 11 (-44325008290146) box27029_11_gram73 box27029_11_gram74
private theorem box27029_11_gram72_checked : box27029_11_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram72_run box27029_11_gram72_left_eq box27029_11_gram72_right_eq box27029_11_gram73_checked box27029_11_gram74_checked

private def box27029_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram71_right.bind (run row27029Orientation.signs 32 0xa072a280a072a280a072a28063b870818671a34165a7a287a17582b3b25381438043637276b13250a4b873b873b571b561b5a0b484b380b353b1a0b150b1b781b431b031))).map Grid.toRows)
private def box27029_11_gram75_run0 : Option (Grid 12) := box27029_11_gram75_run0Rows.map Grid.ofRows
private theorem box27029_11_gram75_run0_eq : (box27029_11_gram71_right.bind (run row27029Orientation.signs 32 0xa072a280a072a280a072a28063b870818671a34165a7a287a17582b3b25381438043637276b13250a4b873b873b571b561b5a0b484b380b353b1a0b150b1b781b431b031)) = box27029_11_gram75_run0 := by decide +kernel

private def box27029_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram75_run0.bind (run row27029Orientation.signs 2 0xa072a280))).map Grid.toRows)
private def box27029_11_gram75_run32 : Option (Grid 12) := box27029_11_gram75_run32Rows.map Grid.ofRows
private theorem box27029_11_gram75_run32_eq : (box27029_11_gram75_run0.bind (run row27029Orientation.signs 2 0xa072a280)) = box27029_11_gram75_run32 := by decide +kernel

private theorem box27029_11_gram75_run : box27029_11_gram71_right.bind (run row27029Orientation.signs 34 0xa072a280a072a280a072a28063b870818671a34165a7a287a17582b3b25381438043637276b13250a4b873b873b571b561b5a0b484b380b353b1a0b150b1b781b431b031) = box27029_11_gram75_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xa072a280a072a280a072a28063b870818671a34165a7a287a17582b3b25381438043637276b13250a4b873b873b571b561b5a0b484b380b353b1a0b150b1b781b431b031 box27029_11_gram75_run0_eq (box27029_11_gram75_run32_eq)

private def box27029_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram75_run32 0 0 3 11 (-44325008290146) false).map Grid.toRows)
private def box27029_11_gram75_left : Option (Grid 12) := box27029_11_gram75_leftRows.map Grid.ofRows
private theorem box27029_11_gram75_left_eq : splitChild? row27029Orientation.signs box27029_11_gram75_run32 0 0 3 11 (-44325008290146) false = box27029_11_gram75_left := by decide +kernel

private def box27029_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram75_run32 0 0 3 11 (-44325008290146) true).map Grid.toRows)
private def box27029_11_gram75_right : Option (Grid 12) := box27029_11_gram75_rightRows.map Grid.ofRows
private theorem box27029_11_gram75_right_eq : splitChild? row27029Orientation.signs box27029_11_gram75_run32 0 0 3 11 (-44325008290146) true = box27029_11_gram75_right := by decide +kernel

private def box27029_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram75_left.bind (run row27029Orientation.signs 32 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3ba536372b27142312180325064a9a3b873a5a6b38043a372637276b150b161b0a2803250a4b873b873b5a3b4a0b484b382b380b3b253b04353b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram76_run0 : Option (Grid 12) := box27029_11_gram76_run0Rows.map Grid.ofRows
private theorem box27029_11_gram76_run0_eq : (box27029_11_gram75_left.bind (run row27029Orientation.signs 32 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3ba536372b27142312180325064a9a3b873a5a6b38043a372637276b150b161b0a2803250a4b873b873b5a3b4a0b484b382b380b3b253b04353b150b1b431b031)) = box27029_11_gram76_run0 := by decide +kernel

private def box27029_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram76_run0.bind (run row27029Orientation.signs 18 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3))).map Grid.toRows)
private def box27029_11_gram76_run32 : Option (Grid 12) := box27029_11_gram76_run32Rows.map Grid.ofRows
private theorem box27029_11_gram76_run32_eq : (box27029_11_gram76_run0.bind (run row27029Orientation.signs 18 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3)) = box27029_11_gram76_run32 := by decide +kernel

private theorem box27029_11_gram76_run : box27029_11_gram75_left.bind (run row27029Orientation.signs 50 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3ba536372b27142312180325064a9a3b873a5a6b38043a372637276b150b161b0a2803250a4b873b873b5a3b4a0b484b382b380b3b253b04353b150b1b431b031) = box27029_11_gram76_run32 :=
  run_from_eq row27029Orientation.signs 32 18 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3ba536372b27142312180325064a9a3b873a5a6b38043a372637276b150b161b0a2803250a4b873b873b5a3b4a0b484b382b380b3b253b04353b150b1b431b031 box27029_11_gram76_run0_eq (box27029_11_gram76_run32_eq)

def box27029_11_gram76 : Tree 12 := .close 50 0xb64364b2b4626352b281b2514231824021404230213064a942b632b663b4a6b365b3b2a3ba536372b27142312180325064a9a3b873a5a6b38043a372637276b150b161b0a2803250a4b873b873b5a3b4a0b484b382b380b3b253b04353b150b1b431b031
private theorem box27029_11_gram76_checked : box27029_11_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram76_run (by decide +kernel)

private def box27029_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram75_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3726352a271a28021806350325063b8a3b4a0b465b380b353b160b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram77_run0 : Option (Grid 12) := box27029_11_gram77_run0Rows.map Grid.ofRows
private theorem box27029_11_gram77_run0_eq : (box27029_11_gram75_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3726352a271a28021806350325063b8a3b4a0b465b380b353b160b150b1b431b031)) = box27029_11_gram77_run0 := by decide +kernel

private theorem box27029_11_gram77_run : box27029_11_gram75_right.bind (run row27029Orientation.signs 28 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3726352a271a28021806350325063b8a3b4a0b465b380b353b160b150b1b431b031) = box27029_11_gram77_run0 :=
  box27029_11_gram77_run0_eq

def box27029_11_gram77 : Tree 12 := .close 28 0xb064605465b364b354b36352605264a9a6b365b3a4b3a3726352a271a28021806350325063b8a3b4a0b465b380b353b160b150b1b431b031
private theorem box27029_11_gram77_checked : box27029_11_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram77_run (by decide +kernel)

def box27029_11_gram75 : Tree 12 := .split 34 0xa072a280a072a280a072a28063b870818671a34165a7a287a17582b3b25381438043637276b13250a4b873b873b571b561b5a0b484b380b353b1a0b150b1b781b431b031 3 11 (-44325008290146) box27029_11_gram76 box27029_11_gram77
private theorem box27029_11_gram75_checked : box27029_11_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram75_run box27029_11_gram75_left_eq box27029_11_gram75_right_eq box27029_11_gram76_checked box27029_11_gram77_checked

def box27029_11_gram71 : Tree 12 := .split 3 0xb410a3b8b031 1 11 (134436407037021) box27029_11_gram72 box27029_11_gram75
private theorem box27029_11_gram71_checked : box27029_11_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram71_run box27029_11_gram71_left_eq box27029_11_gram71_right_eq box27029_11_gram72_checked box27029_11_gram75_checked

private def box27029_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram70_right.bind (run row27029Orientation.signs 32 0x82b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b253218082b33210218082b3b2533210218063b882b386713210814380432150a3b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram78_run0 : Option (Grid 12) := box27029_11_gram78_run0Rows.map Grid.ofRows
private theorem box27029_11_gram78_run0_eq : (box27029_11_gram70_right.bind (run row27029Orientation.signs 32 0x82b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b253218082b33210218082b3b2533210218063b882b386713210814380432150a3b884b353b150b1b431b031)) = box27029_11_gram78_run0 := by decide +kernel

private def box27029_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram78_run0.bind (run row27029Orientation.signs 7 0x82b3b2532180321082b3b2532180))).map Grid.toRows)
private def box27029_11_gram78_run32 : Option (Grid 12) := box27029_11_gram78_run32Rows.map Grid.ofRows
private theorem box27029_11_gram78_run32_eq : (box27029_11_gram78_run0.bind (run row27029Orientation.signs 7 0x82b3b2532180321082b3b2532180)) = box27029_11_gram78_run32 := by decide +kernel

private theorem box27029_11_gram78_run : box27029_11_gram70_right.bind (run row27029Orientation.signs 39 0x82b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b253218082b33210218082b3b2533210218063b882b386713210814380432150a3b884b353b150b1b431b031) = box27029_11_gram78_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x82b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b253218082b33210218082b3b2533210218063b882b386713210814380432150a3b884b353b150b1b431b031 box27029_11_gram78_run0_eq (box27029_11_gram78_run32_eq)

private def box27029_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram78_run32 0 0 1 11 (134436407037021) false).map Grid.toRows)
private def box27029_11_gram78_left : Option (Grid 12) := box27029_11_gram78_leftRows.map Grid.ofRows
private theorem box27029_11_gram78_left_eq : splitChild? row27029Orientation.signs box27029_11_gram78_run32 0 0 1 11 (134436407037021) false = box27029_11_gram78_left := by decide +kernel

private def box27029_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram78_run32 0 0 1 11 (134436407037021) true).map Grid.toRows)
private def box27029_11_gram78_right : Option (Grid 12) := box27029_11_gram78_rightRows.map Grid.ofRows
private theorem box27029_11_gram78_right_eq : splitChild? row27029Orientation.signs box27029_11_gram78_run32 0 0 1 11 (134436407037021) true = box27029_11_gram78_right := by decide +kernel

private def box27029_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram78_left.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba7565b382b3b253a253814380436372a17265b160b1a281b72132802180321073b5a1b5a3b4a4b384b354b382b380b3b25376b153b150b1b431b03161b021803210))).map Grid.toRows)
private def box27029_11_gram79_run0 : Option (Grid 12) := box27029_11_gram79_run0Rows.map Grid.ofRows
private theorem box27029_11_gram79_run0_eq : (box27029_11_gram78_left.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba7565b382b3b253a253814380436372a17265b160b1a281b72132802180321073b5a1b5a3b4a4b384b354b382b380b3b25376b153b150b1b431b03161b021803210)) = box27029_11_gram79_run0 := by decide +kernel

private def box27029_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram79_run0.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba75))).map Grid.toRows)
private def box27029_11_gram79_run32 : Option (Grid 12) := box27029_11_gram79_run32Rows.map Grid.ofRows
private theorem box27029_11_gram79_run32_eq : (box27029_11_gram79_run0.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba75)) = box27029_11_gram79_run32 := by decide +kernel

private def box27029_11_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram79_run32.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a172))).map Grid.toRows)
private def box27029_11_gram79_run64 : Option (Grid 12) := box27029_11_gram79_run64Rows.map Grid.ofRows
private theorem box27029_11_gram79_run64_eq : (box27029_11_gram79_run32.bind (run row27029Orientation.signs 32 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a172)) = box27029_11_gram79_run64 := by decide +kernel

private def box27029_11_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram79_run64.bind (run row27029Orientation.signs 5 0x65425271542142302130))).map Grid.toRows)
private def box27029_11_gram79_run96 : Option (Grid 12) := box27029_11_gram79_run96Rows.map Grid.ofRows
private theorem box27029_11_gram79_run96_eq : (box27029_11_gram79_run64.bind (run row27029Orientation.signs 5 0x65425271542142302130)) = box27029_11_gram79_run96 := by decide +kernel

private theorem box27029_11_gram79_run : box27029_11_gram78_left.bind (run row27029Orientation.signs 101 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba7565b382b3b253a253814380436372a17265b160b1a281b72132802180321073b5a1b5a3b4a4b384b354b382b380b3b25376b153b150b1b431b03161b021803210) = box27029_11_gram79_run96 :=
  run_from_eq row27029Orientation.signs 32 69 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba7565b382b3b253a253814380436372a17265b160b1a281b72132802180321073b5a1b5a3b4a4b384b354b382b380b3b25376b153b150b1b431b03161b021803210 box27029_11_gram79_run0_eq (run_from_eq row27029Orientation.signs 32 37 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba75 box27029_11_gram79_run32_eq (run_from_eq row27029Orientation.signs 32 5 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a172 box27029_11_gram79_run64_eq (box27029_11_gram79_run96_eq)))

def box27029_11_gram79 : Tree 12 := .close 101 0x65425271542142302130321064a932a842b6a396a67593b463b4a694b96465b364b382b3b253a2536352a3b1a451423176212180321064a9ba75a675a3b463b465b364b382b3b253a17263526152b721762161b0a480a2802180321064a963b8ba75a6b365b3a4b382b3b253a082a0726352a0b160b170818671b72161b03280218063503210a3b5ba7565b382b3b253a253814380436372a17265b160b1a281b72132802180321073b5a1b5a3b4a4b384b354b382b380b3b25376b153b150b1b431b03161b021803210
private theorem box27029_11_gram79_checked : box27029_11_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram79_run (by decide +kernel)

private def box27029_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram78_right.bind (run row27029Orientation.signs 32 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b832b8a3b571b5ba7565b382b3b253a253814380436372a172a2818671b7212180325065a773b571b561b5a3b4a4b384b382b3b25376b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_11_gram80_run0 : Option (Grid 12) := box27029_11_gram80_run0Rows.map Grid.ofRows
private theorem box27029_11_gram80_run0_eq : (box27029_11_gram78_right.bind (run row27029Orientation.signs 32 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b832b8a3b571b5ba7565b382b3b253a253814380436372a172a2818671b7212180325065a773b571b561b5a3b4a4b384b382b3b25376b153b150b1b781b431b031)) = box27029_11_gram80_run0 := by decide +kernel

private def box27029_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram80_run0.bind (run row27029Orientation.signs 32 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b8))).map Grid.toRows)
private def box27029_11_gram80_run32 : Option (Grid 12) := box27029_11_gram80_run32Rows.map Grid.ofRows
private theorem box27029_11_gram80_run32_eq : (box27029_11_gram80_run0.bind (run row27029Orientation.signs 32 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b8)) = box27029_11_gram80_run32 := by decide +kernel

private theorem box27029_11_gram80_run : box27029_11_gram78_right.bind (run row27029Orientation.signs 64 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b832b8a3b571b5ba7565b382b3b253a253814380436372a172a2818671b7212180325065a773b571b561b5a3b4a4b384b382b3b25376b153b150b1b781b431b031) = box27029_11_gram80_run32 :=
  run_from_eq row27029Orientation.signs 32 32 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b832b8a3b571b5ba7565b382b3b253a253814380436372a172a2818671b7212180325065a773b571b561b5a3b4a4b384b382b3b25376b153b150b1b781b431b031 box27029_11_gram80_run0_eq (box27029_11_gram80_run32_eq)

def box27029_11_gram80 : Tree 12 := .close 64 0xa3b6a396ba7593b463b4a694b964a6b3a4b364b3a3826352a2718271b721218064a963b8a3b5ba75a175a3b4a6b365b3a4b36352867182715271b721218063b832b8a3b571b5ba7565b382b3b253a253814380436372a172a2818671b7212180325065a773b571b561b5a3b4a4b384b382b3b25376b153b150b1b781b431b031
private theorem box27029_11_gram80_checked : box27029_11_gram80.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram80_run (by decide +kernel)

def box27029_11_gram78 : Tree 12 := .split 39 0x82b3b2532180321082b3b2532180321082b3b2532180321082b3b2532180321082b3b253218082b33210218082b3b2533210218063b882b386713210814380432150a3b884b353b150b1b431b031 1 11 (134436407037021) box27029_11_gram79 box27029_11_gram80
private theorem box27029_11_gram78_checked : box27029_11_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram78_run box27029_11_gram78_left_eq box27029_11_gram78_right_eq box27029_11_gram79_checked box27029_11_gram80_checked

def box27029_11_gram70 : Tree 12 := .split 8 0xb45154104210b05350b1a1b5b053b031 3 11 (-38048662328463) box27029_11_gram71 box27029_11_gram78
private theorem box27029_11_gram70_checked : box27029_11_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram70_run box27029_11_gram70_left_eq box27029_11_gram70_right_eq box27029_11_gram71_checked box27029_11_gram78_checked

private def box27029_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram69_right.bind (run row27029Orientation.signs 12 0x4210a1758671a051541073b571b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_11_gram81_run0 : Option (Grid 12) := box27029_11_gram81_run0Rows.map Grid.ofRows
private theorem box27029_11_gram81_run0_eq : (box27029_11_gram69_right.bind (run row27029Orientation.signs 12 0x4210a1758671a051541073b571b561b550b1b781b051b031)) = box27029_11_gram81_run0 := by decide +kernel

private theorem box27029_11_gram81_run : box27029_11_gram69_right.bind (run row27029Orientation.signs 12 0x4210a1758671a051541073b571b561b550b1b781b051b031) = box27029_11_gram81_run0 :=
  box27029_11_gram81_run0_eq

private def box27029_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram81_run0 0 0 3 11 (-38048662328463) false).map Grid.toRows)
private def box27029_11_gram81_left : Option (Grid 12) := box27029_11_gram81_leftRows.map Grid.ofRows
private theorem box27029_11_gram81_left_eq : splitChild? row27029Orientation.signs box27029_11_gram81_run0 0 0 3 11 (-38048662328463) false = box27029_11_gram81_left := by decide +kernel

private def box27029_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram81_run0 0 0 3 11 (-38048662328463) true).map Grid.toRows)
private def box27029_11_gram81_right : Option (Grid 12) := box27029_11_gram81_rightRows.map Grid.ofRows
private theorem box27029_11_gram81_right_eq : splitChild? row27029Orientation.signs box27029_11_gram81_run0 0 0 3 11 (-38048662328463) true = box27029_11_gram81_right := by decide +kernel

private def box27029_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram81_left.bind (run row27029Orientation.signs 23 0xa072a280a07254b382b3a2538043b45170313250a3b873b8a3b570b5a0b484b354b380b3b04350b1b451b431b031))).map Grid.toRows)
private def box27029_11_gram82_run0 : Option (Grid 12) := box27029_11_gram82_run0Rows.map Grid.ofRows
private theorem box27029_11_gram82_run0_eq : (box27029_11_gram81_left.bind (run row27029Orientation.signs 23 0xa072a280a07254b382b3a2538043b45170313250a3b873b8a3b570b5a0b484b354b380b3b04350b1b451b431b031)) = box27029_11_gram82_run0 := by decide +kernel

private theorem box27029_11_gram82_run : box27029_11_gram81_left.bind (run row27029Orientation.signs 23 0xa072a280a07254b382b3a2538043b45170313250a3b873b8a3b570b5a0b484b354b380b3b04350b1b451b431b031) = box27029_11_gram82_run0 :=
  box27029_11_gram82_run0_eq

private def box27029_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram82_run0 0 0 1 11 (155517751889788) false).map Grid.toRows)
private def box27029_11_gram82_left : Option (Grid 12) := box27029_11_gram82_leftRows.map Grid.ofRows
private theorem box27029_11_gram82_left_eq : splitChild? row27029Orientation.signs box27029_11_gram82_run0 0 0 1 11 (155517751889788) false = box27029_11_gram82_left := by decide +kernel

private def box27029_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram82_run0 0 0 1 11 (155517751889788) true).map Grid.toRows)
private def box27029_11_gram82_right : Option (Grid 12) := box27029_11_gram82_rightRows.map Grid.ofRows
private theorem box27029_11_gram82_right_eq : splitChild? row27029Orientation.signs box27029_11_gram82_run0 0 0 1 11 (155517751889788) true = box27029_11_gram82_right := by decide +kernel

private def box27029_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram82_left.bind (run row27029Orientation.signs 32 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a2536372a0727031a3b852a773a5b275a253a382a37282b3a283b253325063b8a3b482b3b25350b18671a341a4b03250a1b571b570b5b04376b165b150b1b451b431))).map Grid.toRows)
private def box27029_11_gram83_run0 : Option (Grid 12) := box27029_11_gram83_run0Rows.map Grid.ofRows
private theorem box27029_11_gram83_run0_eq : (box27029_11_gram82_left.bind (run row27029Orientation.signs 32 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a2536372a0727031a3b852a773a5b275a253a382a37282b3a283b253325063b8a3b482b3b25350b18671a341a4b03250a1b571b570b5b04376b165b150b1b451b431)) = box27029_11_gram83_run0 := by decide +kernel

private def box27029_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram83_run0.bind (run row27029Orientation.signs 26 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a253))).map Grid.toRows)
private def box27029_11_gram83_run32 : Option (Grid 12) := box27029_11_gram83_run32Rows.map Grid.ofRows
private theorem box27029_11_gram83_run32_eq : (box27029_11_gram83_run0.bind (run row27029Orientation.signs 26 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a253)) = box27029_11_gram83_run32 := by decide +kernel

private theorem box27029_11_gram83_run : box27029_11_gram82_left.bind (run row27029Orientation.signs 58 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a2536372a0727031a3b852a773a5b275a253a382a37282b3a283b253325063b8a3b482b3b25350b18671a341a4b03250a1b571b570b5b04376b165b150b1b451b431) = box27029_11_gram83_run32 :=
  run_from_eq row27029Orientation.signs 32 26 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a2536372a0727031a3b852a773a5b275a253a382a37282b3a283b253325063b8a3b482b3b25350b18671a341a4b03250a1b571b570b5b04376b165b150b1b451b431 box27029_11_gram83_run0_eq (box27029_11_gram83_run32_eq)

def box27029_11_gram83 : Tree 12 := .close 58 0x6420421064a942b6217560b4a6b3b2a3b0a3a07263526052703142b0b4a0218064a971b573a5ba75a6b365b3a4b380a3b783a2536372a0727031a3b852a773a5b275a253a382a37282b3a283b253325063b8a3b482b3b25350b18671a341a4b03250a1b571b570b5b04376b165b150b1b451b431
private theorem box27029_11_gram83_checked : box27029_11_gram83.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram83_run (by decide +kernel)

private def box27029_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram82_right.bind (run row27029Orientation.signs 13 0xa0727031a2b073b873b570b5b275a0b4b781b451b051b431b031))).map Grid.toRows)
private def box27029_11_gram84_run0 : Option (Grid 12) := box27029_11_gram84_run0Rows.map Grid.ofRows
private theorem box27029_11_gram84_run0_eq : (box27029_11_gram82_right.bind (run row27029Orientation.signs 13 0xa0727031a2b073b873b570b5b275a0b4b781b451b051b431b031)) = box27029_11_gram84_run0 := by decide +kernel

private theorem box27029_11_gram84_run : box27029_11_gram82_right.bind (run row27029Orientation.signs 13 0xa0727031a2b073b873b570b5b275a0b4b781b451b051b431b031) = box27029_11_gram84_run0 :=
  box27029_11_gram84_run0_eq

def box27029_11_gram84 : Tree 12 := .close 13 0xa0727031a2b073b873b570b5b275a0b4b781b451b051b431b031
private theorem box27029_11_gram84_checked : box27029_11_gram84.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram84_run (by decide +kernel)

def box27029_11_gram82 : Tree 12 := .split 23 0xa072a280a07254b382b3a2538043b45170313250a3b873b8a3b570b5a0b484b354b380b3b04350b1b451b431b031 1 11 (155517751889788) box27029_11_gram83 box27029_11_gram84
private theorem box27029_11_gram82_checked : box27029_11_gram82.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram82_run box27029_11_gram82_left_eq box27029_11_gram82_right_eq box27029_11_gram83_checked box27029_11_gram84_checked

private def box27029_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram81_right.bind (run row27029Orientation.signs 12 0x3250804350b1a3b863b884b354b381b3b053b043b451b431))).map Grid.toRows)
private def box27029_11_gram85_run0 : Option (Grid 12) := box27029_11_gram85_run0Rows.map Grid.ofRows
private theorem box27029_11_gram85_run0_eq : (box27029_11_gram81_right.bind (run row27029Orientation.signs 12 0x3250804350b1a3b863b884b354b381b3b053b043b451b431)) = box27029_11_gram85_run0 := by decide +kernel

private theorem box27029_11_gram85_run : box27029_11_gram81_right.bind (run row27029Orientation.signs 12 0x3250804350b1a3b863b884b354b381b3b053b043b451b431) = box27029_11_gram85_run0 :=
  box27029_11_gram85_run0_eq

private def box27029_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram85_run0 0 0 1 11 (155517751889788) false).map Grid.toRows)
private def box27029_11_gram85_left : Option (Grid 12) := box27029_11_gram85_leftRows.map Grid.ofRows
private theorem box27029_11_gram85_left_eq : splitChild? row27029Orientation.signs box27029_11_gram85_run0 0 0 1 11 (155517751889788) false = box27029_11_gram85_left := by decide +kernel

private def box27029_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram85_run0 0 0 1 11 (155517751889788) true).map Grid.toRows)
private def box27029_11_gram85_right : Option (Grid 12) := box27029_11_gram85_rightRows.map Grid.ofRows
private theorem box27029_11_gram85_right_eq : splitChild? row27029Orientation.signs box27029_11_gram85_run0 0 0 1 11 (155517751889788) true = box27029_11_gram85_right := by decide +kernel

private def box27029_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram85_left.bind (run row27029Orientation.signs 32 0xb064605465b364b36352605264a9a6b365b3a4b3a3826352a3b1a27165b382b3b2536372a172a28182712180325065a773b571b5a3b4a4b382b380b3b25376b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram86_run0 : Option (Grid 12) := box27029_11_gram86_run0Rows.map Grid.ofRows
private theorem box27029_11_gram86_run0_eq : (box27029_11_gram85_left.bind (run row27029Orientation.signs 32 0xb064605465b364b36352605264a9a6b365b3a4b3a3826352a3b1a27165b382b3b2536372a172a28182712180325065a773b571b5a3b4a4b382b380b3b25376b150b1b431b031)) = box27029_11_gram86_run0 := by decide +kernel

private def box27029_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram86_run0.bind (run row27029Orientation.signs 3 0xb064605465b3))).map Grid.toRows)
private def box27029_11_gram86_run32 : Option (Grid 12) := box27029_11_gram86_run32Rows.map Grid.ofRows
private theorem box27029_11_gram86_run32_eq : (box27029_11_gram86_run0.bind (run row27029Orientation.signs 3 0xb064605465b3)) = box27029_11_gram86_run32 := by decide +kernel

private theorem box27029_11_gram86_run : box27029_11_gram85_left.bind (run row27029Orientation.signs 35 0xb064605465b364b36352605264a9a6b365b3a4b3a3826352a3b1a27165b382b3b2536372a172a28182712180325065a773b571b5a3b4a4b382b380b3b25376b150b1b431b031) = box27029_11_gram86_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0xb064605465b364b36352605264a9a6b365b3a4b3a3826352a3b1a27165b382b3b2536372a172a28182712180325065a773b571b5a3b4a4b382b380b3b25376b150b1b431b031 box27029_11_gram86_run0_eq (box27029_11_gram86_run32_eq)

def box27029_11_gram86 : Tree 12 := .close 35 0xb064605465b364b36352605264a9a6b365b3a4b3a3826352a3b1a27165b382b3b2536372a172a28182712180325065a773b571b5a3b4a4b382b380b3b25376b150b1b431b031
private theorem box27029_11_gram86_checked : box27029_11_gram86.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram86_run (by decide +kernel)

private def box27029_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram85_right.bind (run row27029Orientation.signs 32 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53a382a082a372a072b752735263526052218052a765b3a2b382b380b3b253637276b1b451325073b5ba75b275a3b4a4b354b370b150b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_11_gram87_run0 : Option (Grid 12) := box27029_11_gram87_run0Rows.map Grid.ofRows
private theorem box27029_11_gram87_run0_eq : (box27029_11_gram85_right.bind (run row27029Orientation.signs 32 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53a382a082a372a072b752735263526052218052a765b3a2b382b380b3b253637276b1b451325073b5ba75b275a3b4a4b354b370b150b1b781b451b051b431b031)) = box27029_11_gram87_run0 := by decide +kernel

private def box27029_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram87_run0.bind (run row27029Orientation.signs 20 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53))).map Grid.toRows)
private def box27029_11_gram87_run32 : Option (Grid 12) := box27029_11_gram87_run32Rows.map Grid.ofRows
private theorem box27029_11_gram87_run32_eq : (box27029_11_gram87_run0.bind (run row27029Orientation.signs 20 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53)) = box27029_11_gram87_run32 := by decide +kernel

private theorem box27029_11_gram87_run : box27029_11_gram85_right.bind (run row27029Orientation.signs 52 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53a382a082a372a072b752735263526052218052a765b3a2b382b380b3b253637276b1b451325073b5ba75b275a3b4a4b354b370b150b1b781b451b051b431b031) = box27029_11_gram87_run32 :=
  run_from_eq row27029Orientation.signs 32 20 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53a382a082a372a072b752735263526052218052a765b3a2b382b380b3b253637276b1b451325073b5ba75b275a3b4a4b354b370b150b1b781b451b051b431b031 box27029_11_gram87_run0_eq (box27029_11_gram87_run32_eq)

def box27029_11_gram87 : Tree 12 := .close 52 0xb462645254b1b2514231b4a0b46065402130321064a932a821b5ba75b275a3b4a6b365b3a4b3ba53a382a082a372a072b752735263526052218052a765b3a2b382b380b3b253637276b1b451325073b5ba75b275a3b4a4b354b370b150b1b781b451b051b431b031
private theorem box27029_11_gram87_checked : box27029_11_gram87.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram87_run (by decide +kernel)

def box27029_11_gram85 : Tree 12 := .split 12 0x3250804350b1a3b863b884b354b381b3b053b043b451b431 1 11 (155517751889788) box27029_11_gram86 box27029_11_gram87
private theorem box27029_11_gram85_checked : box27029_11_gram85.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram85_run box27029_11_gram85_left_eq box27029_11_gram85_right_eq box27029_11_gram86_checked box27029_11_gram87_checked

def box27029_11_gram81 : Tree 12 := .split 12 0x4210a1758671a051541073b571b561b550b1b781b051b031 3 11 (-38048662328463) box27029_11_gram82 box27029_11_gram85
private theorem box27029_11_gram81_checked : box27029_11_gram81.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram81_run box27029_11_gram81_left_eq box27029_11_gram81_right_eq box27029_11_gram82_checked box27029_11_gram85_checked

def box27029_11_gram69 : Tree 12 := .split 0 0x0 1 11 (144977079463405) box27029_11_gram70 box27029_11_gram81
theorem box27029_11_gram69_checked : box27029_11_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram69_run box27029_11_gram69_left_eq box27029_11_gram69_right_eq box27029_11_gram70_checked box27029_11_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
