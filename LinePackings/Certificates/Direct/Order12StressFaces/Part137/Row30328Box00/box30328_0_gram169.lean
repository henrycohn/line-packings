module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram79_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7))).map Grid.toRows)
private def box30328_0_gram169_run0 : Option (Grid 12) := box30328_0_gram169_run0Rows.map Grid.ofRows
private theorem box30328_0_gram169_run0_eq : (box30328_0_gram79_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7)) = box30328_0_gram169_run0 := by decide +kernel

private theorem box30328_0_gram169_run : box30328_0_gram79_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7) = box30328_0_gram169_run0 :=
  box30328_0_gram169_run0_eq

private def box30328_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram169_run0 0 0 0 5 (156381920337462) false).map Grid.toRows)
private def box30328_0_gram169_left : Option (Grid 12) := box30328_0_gram169_leftRows.map Grid.ofRows
private theorem box30328_0_gram169_left_eq : splitChild? row30328Orientation.signs box30328_0_gram169_run0 0 0 0 5 (156381920337462) false = box30328_0_gram169_left := by decide +kernel

private def box30328_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram169_run0 0 0 0 5 (156381920337462) true).map Grid.toRows)
private def box30328_0_gram169_right : Option (Grid 12) := box30328_0_gram169_rightRows.map Grid.ofRows
private theorem box30328_0_gram169_right_eq : splitChild? row30328Orientation.signs box30328_0_gram169_run0 0 0 0 5 (156381920337462) true = box30328_0_gram169_right := by decide +kernel

private def box30328_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram169_left.bind (run row30328Orientation.signs 17 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150))).map Grid.toRows)
private def box30328_0_gram170_run0 : Option (Grid 12) := box30328_0_gram170_run0Rows.map Grid.ofRows
private theorem box30328_0_gram170_run0_eq : (box30328_0_gram169_left.bind (run row30328Orientation.signs 17 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150)) = box30328_0_gram170_run0 := by decide +kernel

private theorem box30328_0_gram170_run : box30328_0_gram169_left.bind (run row30328Orientation.signs 17 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150) = box30328_0_gram170_run0 :=
  box30328_0_gram170_run0_eq

def box30328_0_gram170 : Tree 12 := .close 17 0xa076a6b5ba756052a05165707560a120a0765076a6b5ba75a0626052a05165702150
private theorem box30328_0_gram170_checked : box30328_0_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram170_run (by decide +kernel)

private theorem box30328_0_gram171_run : box30328_0_gram169_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram169_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram169_right

private def box30328_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram169_right 0 0 0 7 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram171_left : Option (Grid 12) := box30328_0_gram171_leftRows.map Grid.ofRows
private theorem box30328_0_gram171_left_eq : splitChild? row30328Orientation.signs box30328_0_gram169_right 0 0 0 7 (61200558828427) false = box30328_0_gram171_left := by decide +kernel

private def box30328_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram169_right 0 0 0 7 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram171_right : Option (Grid 12) := box30328_0_gram171_rightRows.map Grid.ofRows
private theorem box30328_0_gram171_right_eq : splitChild? row30328Orientation.signs box30328_0_gram169_right 0 0 0 7 (61200558828427) true = box30328_0_gram171_right := by decide +kernel

private def box30328_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram171_left.bind (run row30328Orientation.signs 7 0x7065506265706520506260526570))).map Grid.toRows)
private def box30328_0_gram172_run0 : Option (Grid 12) := box30328_0_gram172_run0Rows.map Grid.ofRows
private theorem box30328_0_gram172_run0_eq : (box30328_0_gram171_left.bind (run row30328Orientation.signs 7 0x7065506265706520506260526570)) = box30328_0_gram172_run0 := by decide +kernel

private theorem box30328_0_gram172_run : box30328_0_gram171_left.bind (run row30328Orientation.signs 7 0x7065506265706520506260526570) = box30328_0_gram172_run0 :=
  box30328_0_gram172_run0_eq

def box30328_0_gram172 : Tree 12 := .close 7 0x7065506265706520506260526570
private theorem box30328_0_gram172_checked : box30328_0_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram172_run (by decide +kernel)

private def box30328_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram171_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_0_gram173_run0 : Option (Grid 12) := box30328_0_gram173_run0Rows.map Grid.ofRows
private theorem box30328_0_gram173_run0_eq : (box30328_0_gram171_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_0_gram173_run0 := by decide +kernel

private theorem box30328_0_gram173_run : box30328_0_gram171_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_0_gram173_run0 :=
  box30328_0_gram173_run0_eq

private def box30328_0_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram173_run0 0 0 5 7 (-68524970229673) false).map Grid.toRows)
private def box30328_0_gram173_left : Option (Grid 12) := box30328_0_gram173_leftRows.map Grid.ofRows
private theorem box30328_0_gram173_left_eq : splitChild? row30328Orientation.signs box30328_0_gram173_run0 0 0 5 7 (-68524970229673) false = box30328_0_gram173_left := by decide +kernel

private def box30328_0_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram173_run0 0 0 5 7 (-68524970229673) true).map Grid.toRows)
private def box30328_0_gram173_right : Option (Grid 12) := box30328_0_gram173_rightRows.map Grid.ofRows
private theorem box30328_0_gram173_right_eq : splitChild? row30328Orientation.signs box30328_0_gram173_run0 0 0 5 7 (-68524970229673) true = box30328_0_gram173_right := by decide +kernel

private def box30328_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram173_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75))).map Grid.toRows)
private def box30328_0_gram174_run0 : Option (Grid 12) := box30328_0_gram174_run0Rows.map Grid.ofRows
private theorem box30328_0_gram174_run0_eq : (box30328_0_gram173_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75)) = box30328_0_gram174_run0 := by decide +kernel

private theorem box30328_0_gram174_run : box30328_0_gram173_left.bind (run row30328Orientation.signs 5 0x8073605265b787b5ba75) = box30328_0_gram174_run0 :=
  box30328_0_gram174_run0_eq

private def box30328_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram174_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram174_left : Option (Grid 12) := box30328_0_gram174_leftRows.map Grid.ofRows
private theorem box30328_0_gram174_left_eq : splitChild? row30328Orientation.signs box30328_0_gram174_run0 0 0 0 5 (180177260714721) false = box30328_0_gram174_left := by decide +kernel

private def box30328_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram174_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram174_right : Option (Grid 12) := box30328_0_gram174_rightRows.map Grid.ofRows
private theorem box30328_0_gram174_right_eq : splitChild? row30328Orientation.signs box30328_0_gram174_run0 0 0 0 5 (180177260714721) true = box30328_0_gram174_right := by decide +kernel

private def box30328_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram174_left.bind (run row30328Orientation.signs 19 0x76808760873080b6b085b06580658073b05260528670657087606520b2a6a6b5605265706520))).map Grid.toRows)
private def box30328_0_gram175_run0 : Option (Grid 12) := box30328_0_gram175_run0Rows.map Grid.ofRows
private theorem box30328_0_gram175_run0_eq : (box30328_0_gram174_left.bind (run row30328Orientation.signs 19 0x76808760873080b6b085b06580658073b05260528670657087606520b2a6a6b5605265706520)) = box30328_0_gram175_run0 := by decide +kernel

private theorem box30328_0_gram175_run : box30328_0_gram174_left.bind (run row30328Orientation.signs 19 0x76808760873080b6b085b06580658073b05260528670657087606520b2a6a6b5605265706520) = box30328_0_gram175_run0 :=
  box30328_0_gram175_run0_eq

def box30328_0_gram175 : Tree 12 := .close 19 0x76808760873080b6b085b06580658073b05260528670657087606520b2a6a6b5605265706520
private theorem box30328_0_gram175_checked : box30328_0_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram175_run (by decide +kernel)

private def box30328_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram174_right.bind (run row30328Orientation.signs 29 0x85208073805282a087608210a8b782b68073867087608150807386708760807360528760807387656520605265208675a0526052b25121506520))).map Grid.toRows)
private def box30328_0_gram176_run0 : Option (Grid 12) := box30328_0_gram176_run0Rows.map Grid.ofRows
private theorem box30328_0_gram176_run0_eq : (box30328_0_gram174_right.bind (run row30328Orientation.signs 29 0x85208073805282a087608210a8b782b68073867087608150807386708760807360528760807387656520605265208675a0526052b25121506520)) = box30328_0_gram176_run0 := by decide +kernel

private theorem box30328_0_gram176_run : box30328_0_gram174_right.bind (run row30328Orientation.signs 29 0x85208073805282a087608210a8b782b68073867087608150807386708760807360528760807387656520605265208675a0526052b25121506520) = box30328_0_gram176_run0 :=
  box30328_0_gram176_run0_eq

def box30328_0_gram176 : Tree 12 := .close 29 0x85208073805282a087608210a8b782b68073867087608150807386708760807360528760807387656520605265208675a0526052b25121506520
private theorem box30328_0_gram176_checked : box30328_0_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram176_run (by decide +kernel)

def box30328_0_gram174 : Tree 12 := .split 5 0x8073605265b787b5ba75 0 5 (180177260714721) box30328_0_gram175 box30328_0_gram176
private theorem box30328_0_gram174_checked : box30328_0_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram174_run box30328_0_gram174_left_eq box30328_0_gram174_right_eq box30328_0_gram175_checked box30328_0_gram176_checked

private def box30328_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram173_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570))).map Grid.toRows)
private def box30328_0_gram177_run0 : Option (Grid 12) := box30328_0_gram177_run0Rows.map Grid.ofRows
private theorem box30328_0_gram177_run0_eq : (box30328_0_gram173_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570)) = box30328_0_gram177_run0 := by decide +kernel

private theorem box30328_0_gram177_run : box30328_0_gram173_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570) = box30328_0_gram177_run0 :=
  box30328_0_gram177_run0_eq

def box30328_0_gram177 : Tree 12 := .close 3 0xb5a6ba756570
private theorem box30328_0_gram177_checked : box30328_0_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram177_run (by decide +kernel)

def box30328_0_gram173 : Tree 12 := .split 1 0xa073 5 7 (-68524970229673) box30328_0_gram174 box30328_0_gram177
private theorem box30328_0_gram173_checked : box30328_0_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram173_run box30328_0_gram173_left_eq box30328_0_gram173_right_eq box30328_0_gram174_checked box30328_0_gram177_checked

def box30328_0_gram171 : Tree 12 := .split 0 0x0 0 7 (61200558828427) box30328_0_gram172 box30328_0_gram173
private theorem box30328_0_gram171_checked : box30328_0_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram171_run box30328_0_gram171_left_eq box30328_0_gram171_right_eq box30328_0_gram172_checked box30328_0_gram173_checked

def box30328_0_gram169 : Tree 12 := .split 4 0x75a6605265b765a7 0 5 (156381920337462) box30328_0_gram170 box30328_0_gram171
theorem box30328_0_gram169_checked : box30328_0_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram169_run box30328_0_gram169_left_eq box30328_0_gram169_right_eq box30328_0_gram170_checked box30328_0_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
