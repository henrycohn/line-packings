module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram141_left.bind (run row12133Orientation.signs 13 0x90314031b58093849381b0318031b19881434381918481434381))).map Grid.toRows)
private def box12133_10_gram142_run0 : Option (Grid 12) := box12133_10_gram142_run0Rows.map Grid.ofRows
private theorem box12133_10_gram142_run0_eq : (box12133_10_gram141_left.bind (run row12133Orientation.signs 13 0x90314031b58093849381b0318031b19881434381918481434381)) = box12133_10_gram142_run0 := by decide +kernel

private theorem box12133_10_gram142_run : box12133_10_gram141_left.bind (run row12133Orientation.signs 13 0x90314031b58093849381b0318031b19881434381918481434381) = box12133_10_gram142_run0 :=
  box12133_10_gram142_run0_eq

private def box12133_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram142_run0 0 0 1 10 (47336463770565) false).map Grid.toRows)
private def box12133_10_gram142_left : Option (Grid 12) := box12133_10_gram142_leftRows.map Grid.ofRows
private theorem box12133_10_gram142_left_eq : splitChild? row12133Orientation.signs box12133_10_gram142_run0 0 0 1 10 (47336463770565) false = box12133_10_gram142_left := by decide +kernel

private def box12133_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram142_run0 0 0 1 10 (47336463770565) true).map Grid.toRows)
private def box12133_10_gram142_right : Option (Grid 12) := box12133_10_gram142_rightRows.map Grid.ofRows
private theorem box12133_10_gram142_right_eq : splitChild? row12133Orientation.signs box12133_10_gram142_run0 0 0 1 10 (47336463770565) true = box12133_10_gram142_right := by decide +kernel

private def box12133_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram142_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_10_gram143_run0 : Option (Grid 12) := box12133_10_gram143_run0Rows.map Grid.ofRows
private theorem box12133_10_gram143_run0_eq : (box12133_10_gram142_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_10_gram143_run0 := by decide +kernel

private theorem box12133_10_gram143_run : box12133_10_gram142_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_10_gram143_run0 :=
  box12133_10_gram143_run0_eq

private def box12133_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram143_run0 0 0 4 8 (49001768552803) false).map Grid.toRows)
private def box12133_10_gram143_left : Option (Grid 12) := box12133_10_gram143_leftRows.map Grid.ofRows
private theorem box12133_10_gram143_left_eq : splitChild? row12133Orientation.signs box12133_10_gram143_run0 0 0 4 8 (49001768552803) false = box12133_10_gram143_left := by decide +kernel

private def box12133_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram143_run0 0 0 4 8 (49001768552803) true).map Grid.toRows)
private def box12133_10_gram143_right : Option (Grid 12) := box12133_10_gram143_rightRows.map Grid.ofRows
private theorem box12133_10_gram143_right_eq : splitChild? row12133Orientation.signs box12133_10_gram143_run0 0 0 4 8 (49001768552803) true = box12133_10_gram143_right := by decide +kernel

private def box12133_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram143_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b3324042b343b1b231b03132404210b3989384b493938140818031403181434381b398b1989384918481434381))).map Grid.toRows)
private def box12133_10_gram144_run0 : Option (Grid 12) := box12133_10_gram144_run0Rows.map Grid.ofRows
private theorem box12133_10_gram144_run0_eq : (box12133_10_gram143_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b3324042b343b1b231b03132404210b3989384b493938140818031403181434381b398b1989384918481434381)) = box12133_10_gram144_run0 := by decide +kernel

private theorem box12133_10_gram144_run : box12133_10_gram143_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b3324042b343b1b231b03132404210b3989384b493938140818031403181434381b398b1989384918481434381) = box12133_10_gram144_run0 :=
  box12133_10_gram144_run0_eq

def box12133_10_gram144 : Tree 12 := .close 29 0xb062603232b1b2312130321021b3324042b343b1b231b03132404210b3989384b493938140818031403181434381b398b1989384918481434381
private theorem box12133_10_gram144_checked : box12133_10_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram143_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram144_run (by decide +kernel)

private def box12133_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram143_right.bind (run row12133Orientation.signs 11 0x814343b14031b198b384814343b1b384b1844381b498))).map Grid.toRows)
private def box12133_10_gram145_run0 : Option (Grid 12) := box12133_10_gram145_run0Rows.map Grid.ofRows
private theorem box12133_10_gram145_run0_eq : (box12133_10_gram143_right.bind (run row12133Orientation.signs 11 0x814343b14031b198b384814343b1b384b1844381b498)) = box12133_10_gram145_run0 := by decide +kernel

private theorem box12133_10_gram145_run : box12133_10_gram143_right.bind (run row12133Orientation.signs 11 0x814343b14031b198b384814343b1b384b1844381b498) = box12133_10_gram145_run0 :=
  box12133_10_gram145_run0_eq

private def box12133_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram145_run0 0 0 1 8 (175133090980548) false).map Grid.toRows)
private def box12133_10_gram145_left : Option (Grid 12) := box12133_10_gram145_leftRows.map Grid.ofRows
private theorem box12133_10_gram145_left_eq : splitChild? row12133Orientation.signs box12133_10_gram145_run0 0 0 1 8 (175133090980548) false = box12133_10_gram145_left := by decide +kernel

private def box12133_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram145_run0 0 0 1 8 (175133090980548) true).map Grid.toRows)
private def box12133_10_gram145_right : Option (Grid 12) := box12133_10_gram145_rightRows.map Grid.ofRows
private theorem box12133_10_gram145_right_eq : splitChild? row12133Orientation.signs box12133_10_gram145_run0 0 0 1 8 (175133090980548) true = box12133_10_gram145_right := by decide +kernel

private def box12133_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram145_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5b3844031213054b843b1b58032404210b384b08443b14031b198438140818031))).map Grid.toRows)
private def box12133_10_gram146_run0 : Option (Grid 12) := box12133_10_gram146_run0Rows.map Grid.ofRows
private theorem box12133_10_gram146_run0_eq : (box12133_10_gram145_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5b3844031213054b843b1b58032404210b384b08443b14031b198438140818031)) = box12133_10_gram146_run0 := by decide +kernel

private theorem box12133_10_gram146_run : box12133_10_gram145_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5b3844031213054b843b1b58032404210b384b08443b14031b198438140818031) = box12133_10_gram146_run0 :=
  box12133_10_gram146_run0_eq

def box12133_10_gram146 : Tree 12 := .close 31 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5b3844031213054b843b1b58032404210b384b08443b14031b198438140818031
private theorem box12133_10_gram146_checked : box12133_10_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram146_run (by decide +kernel)

private def box12133_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram145_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b0434031324021304210b38442b343b1b231403132404210b498b198b38491844083438184318031))).map Grid.toRows)
private def box12133_10_gram147_run0 : Option (Grid 12) := box12133_10_gram147_run0Rows.map Grid.ofRows
private theorem box12133_10_gram147_run0_eq : (box12133_10_gram145_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b0434031324021304210b38442b343b1b231403132404210b498b198b38491844083438184318031)) = box12133_10_gram147_run0 := by decide +kernel

private theorem box12133_10_gram147_run : box12133_10_gram145_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b0434031324021304210b38442b343b1b231403132404210b498b198b38491844083438184318031) = box12133_10_gram147_run0 :=
  box12133_10_gram147_run0_eq

def box12133_10_gram147 : Tree 12 := .close 26 0xb0626032b2312130321021b3b0434031324021304210b38442b343b1b231403132404210b498b198b38491844083438184318031
private theorem box12133_10_gram147_checked : box12133_10_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram147_run (by decide +kernel)

def box12133_10_gram145 : Tree 12 := .split 11 0x814343b14031b198b384814343b1b384b1844381b498 1 8 (175133090980548) box12133_10_gram146 box12133_10_gram147
private theorem box12133_10_gram145_checked : box12133_10_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram143_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram145_run box12133_10_gram145_left_eq box12133_10_gram145_right_eq box12133_10_gram146_checked box12133_10_gram147_checked

def box12133_10_gram143 : Tree 12 := .split 1 0x42a1 4 8 (49001768552803) box12133_10_gram144 box12133_10_gram145
private theorem box12133_10_gram143_checked : box12133_10_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram143_run box12133_10_gram143_left_eq box12133_10_gram143_right_eq box12133_10_gram144_checked box12133_10_gram145_checked

private theorem box12133_10_gram148_run : box12133_10_gram142_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram142_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram142_right

private def box12133_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram142_right 0 0 4 8 (49001768552803) false).map Grid.toRows)
private def box12133_10_gram148_left : Option (Grid 12) := box12133_10_gram148_leftRows.map Grid.ofRows
private theorem box12133_10_gram148_left_eq : splitChild? row12133Orientation.signs box12133_10_gram142_right 0 0 4 8 (49001768552803) false = box12133_10_gram148_left := by decide +kernel

private def box12133_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram142_right 0 0 4 8 (49001768552803) true).map Grid.toRows)
private def box12133_10_gram148_right : Option (Grid 12) := box12133_10_gram148_rightRows.map Grid.ofRows
private theorem box12133_10_gram148_right_eq : splitChild? row12133Orientation.signs box12133_10_gram142_right 0 0 4 8 (49001768552803) true = box12133_10_gram148_right := by decide +kernel

private def box12133_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram148_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b198b0985098ba8551a481434381a08190814081ba71a941a841a041b731903180314031b58054b8b498b198b0989384918490848143ba8143814081a841))).map Grid.toRows)
private def box12133_10_gram149_run0 : Option (Grid 12) := box12133_10_gram149_run0Rows.map Grid.ofRows
private theorem box12133_10_gram149_run0_eq : (box12133_10_gram148_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b198b0985098ba8551a481434381a08190814081ba71a941a841a041b731903180314031b58054b8b498b198b0989384918490848143ba8143814081a841)) = box12133_10_gram149_run0 := by decide +kernel

private def box12133_10_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram149_run0.bind (run row12133Orientation.signs 10 0xb052b5a1b2a150a1ba51ba41a041b58051a950a9))).map Grid.toRows)
private def box12133_10_gram149_run32 : Option (Grid 12) := box12133_10_gram149_run32Rows.map Grid.ofRows
private theorem box12133_10_gram149_run32_eq : (box12133_10_gram149_run0.bind (run row12133Orientation.signs 10 0xb052b5a1b2a150a1ba51ba41a041b58051a950a9)) = box12133_10_gram149_run32 := by decide +kernel

private theorem box12133_10_gram149_run : box12133_10_gram148_left.bind (run row12133Orientation.signs 42 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b198b0985098ba8551a481434381a08190814081ba71a941a841a041b731903180314031b58054b8b498b198b0989384918490848143ba8143814081a841) = box12133_10_gram149_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b198b0985098ba8551a481434381a08190814081ba71a941a841a041b731903180314031b58054b8b498b198b0989384918490848143ba8143814081a841 box12133_10_gram149_run0_eq (box12133_10_gram149_run32_eq)

def box12133_10_gram149 : Tree 12 := .close 42 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b198b0985098ba8551a481434381a08190814081ba71a941a841a041b731903180314031b58054b8b498b198b0989384918490848143ba8143814081a841
private theorem box12133_10_gram149_checked : box12133_10_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram148_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram149_run (by decide +kernel)

private def box12133_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram148_right.bind (run row12133Orientation.signs 28 0x108551a454b8b54151a454a154b851a45183b58054b8b04343b180314031b5805398b198b38493848143b04343b14031b384b18443b1b498))).map Grid.toRows)
private def box12133_10_gram150_run0 : Option (Grid 12) := box12133_10_gram150_run0Rows.map Grid.ofRows
private theorem box12133_10_gram150_run0_eq : (box12133_10_gram148_right.bind (run row12133Orientation.signs 28 0x108551a454b8b54151a454a154b851a45183b58054b8b04343b180314031b5805398b198b38493848143b04343b14031b384b18443b1b498)) = box12133_10_gram150_run0 := by decide +kernel

private theorem box12133_10_gram150_run : box12133_10_gram148_right.bind (run row12133Orientation.signs 28 0x108551a454b8b54151a454a154b851a45183b58054b8b04343b180314031b5805398b198b38493848143b04343b14031b384b18443b1b498) = box12133_10_gram150_run0 :=
  box12133_10_gram150_run0_eq

def box12133_10_gram150 : Tree 12 := .close 28 0x108551a454b8b54151a454a154b851a45183b58054b8b04343b180314031b5805398b198b38493848143b04343b14031b384b18443b1b498
private theorem box12133_10_gram150_checked : box12133_10_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram148_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram150_run (by decide +kernel)

def box12133_10_gram148 : Tree 12 := .split 0 0x0 4 8 (49001768552803) box12133_10_gram149 box12133_10_gram150
private theorem box12133_10_gram148_checked : box12133_10_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram142_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram148_run box12133_10_gram148_left_eq box12133_10_gram148_right_eq box12133_10_gram149_checked box12133_10_gram150_checked

def box12133_10_gram142 : Tree 12 := .split 13 0x90314031b58093849381b0318031b19881434381918481434381 1 10 (47336463770565) box12133_10_gram143 box12133_10_gram148
theorem box12133_10_gram142_checked : box12133_10_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram142_run box12133_10_gram142_left_eq box12133_10_gram142_right_eq box12133_10_gram143_checked box12133_10_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
