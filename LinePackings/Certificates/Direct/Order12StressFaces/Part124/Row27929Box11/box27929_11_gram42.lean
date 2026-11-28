module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.Bounds

/-! # Gram checks for row 27929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210756371633271))).map Grid.toRows)
private def box27929_11_gram42_run0 : Option (Grid 12) := box27929_11_gram42_run0Rows.map Grid.ofRows
private theorem box27929_11_gram42_run0_eq : (box27929_11_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210756371633271)) = box27929_11_gram42_run0 := by decide +kernel

private theorem box27929_11_gram42_run : box27929_11_gram0_right.bind (run row27929Orientation.signs 11 0x70323210213032102130321021303210756371633271) = box27929_11_gram42_run0 :=
  box27929_11_gram42_run0_eq

private def box27929_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram42_run0 0 0 0 7 (97631914600689) false).map Grid.toRows)
private def box27929_11_gram42_left : Option (Grid 12) := box27929_11_gram42_leftRows.map Grid.ofRows
private theorem box27929_11_gram42_left_eq : splitChild? row27929Orientation.signs box27929_11_gram42_run0 0 0 0 7 (97631914600689) false = box27929_11_gram42_left := by decide +kernel

private def box27929_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram42_run0 0 0 0 7 (97631914600689) true).map Grid.toRows)
private def box27929_11_gram42_right : Option (Grid 12) := box27929_11_gram42_rightRows.map Grid.ofRows
private theorem box27929_11_gram42_right_eq : splitChild? row27929Orientation.signs box27929_11_gram42_run0 0 0 0 7 (97631914600689) true = box27929_11_gram42_right := by decide +kernel

private def box27929_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram42_left.bind (run row27929Orientation.signs 32 0x10b5b17575b371939783b073b13291327032507153212130732071207510321075b352b3716391625071705163215321502132702130b38775b35263b0726132703232707320))).map Grid.toRows)
private def box27929_11_gram43_run0 : Option (Grid 12) := box27929_11_gram43_run0Rows.map Grid.ofRows
private theorem box27929_11_gram43_run0_eq : (box27929_11_gram42_left.bind (run row27929Orientation.signs 32 0x10b5b17575b371939783b073b13291327032507153212130732071207510321075b352b3716391625071705163215321502132702130b38775b35263b0726132703232707320)) = box27929_11_gram43_run0 := by decide +kernel

private def box27929_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram43_run0.bind (run row27929Orientation.signs 3 0x10b5b17575b3))).map Grid.toRows)
private def box27929_11_gram43_run32 : Option (Grid 12) := box27929_11_gram43_run32Rows.map Grid.ofRows
private theorem box27929_11_gram43_run32_eq : (box27929_11_gram43_run0.bind (run row27929Orientation.signs 3 0x10b5b17575b3)) = box27929_11_gram43_run32 := by decide +kernel

private theorem box27929_11_gram43_run : box27929_11_gram42_left.bind (run row27929Orientation.signs 35 0x10b5b17575b371939783b073b13291327032507153212130732071207510321075b352b3716391625071705163215321502132702130b38775b35263b0726132703232707320) = box27929_11_gram43_run32 :=
  run_from_eq row27929Orientation.signs 32 3 0x10b5b17575b371939783b073b13291327032507153212130732071207510321075b352b3716391625071705163215321502132702130b38775b35263b0726132703232707320 box27929_11_gram43_run0_eq (box27929_11_gram43_run32_eq)

def box27929_11_gram43 : Tree 12 := .close 35 0x10b5b17575b371939783b073b13291327032507153212130732071207510321075b352b3716391625071705163215321502132702130b38775b35263b0726132703232707320
private theorem box27929_11_gram43_checked : box27929_11_gram43.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram43_run (by decide +kernel)

private theorem box27929_11_gram44_run : box27929_11_gram42_right.bind (run row27929Orientation.signs 0 0x0) = box27929_11_gram42_right :=
  run_from_zero row27929Orientation.signs 0 box27929_11_gram42_right

private def box27929_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram42_right 0 0 3 7 (162945331901452) false).map Grid.toRows)
private def box27929_11_gram44_left : Option (Grid 12) := box27929_11_gram44_leftRows.map Grid.ofRows
private theorem box27929_11_gram44_left_eq : splitChild? row27929Orientation.signs box27929_11_gram42_right 0 0 3 7 (162945331901452) false = box27929_11_gram44_left := by decide +kernel

private def box27929_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram42_right 0 0 3 7 (162945331901452) true).map Grid.toRows)
private def box27929_11_gram44_right : Option (Grid 12) := box27929_11_gram44_rightRows.map Grid.ofRows
private theorem box27929_11_gram44_right_eq : splitChild? row27929Orientation.signs box27929_11_gram42_right 0 0 3 7 (162945331901452) true = box27929_11_gram44_right := by decide +kernel

private def box27929_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram44_left.bind (run row27929Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27929_11_gram45_run0 : Option (Grid 12) := box27929_11_gram45_run0Rows.map Grid.ofRows
private theorem box27929_11_gram45_run0_eq : (box27929_11_gram44_left.bind (run row27929Orientation.signs 1 0x9783)) = box27929_11_gram45_run0 := by decide +kernel

private theorem box27929_11_gram45_run : box27929_11_gram44_left.bind (run row27929Orientation.signs 1 0x9783) = box27929_11_gram45_run0 :=
  box27929_11_gram45_run0_eq

private def box27929_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram45_run0 0 0 0 7 (120505745619686) false).map Grid.toRows)
private def box27929_11_gram45_left : Option (Grid 12) := box27929_11_gram45_leftRows.map Grid.ofRows
private theorem box27929_11_gram45_left_eq : splitChild? row27929Orientation.signs box27929_11_gram45_run0 0 0 0 7 (120505745619686) false = box27929_11_gram45_left := by decide +kernel

private def box27929_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram45_run0 0 0 0 7 (120505745619686) true).map Grid.toRows)
private def box27929_11_gram45_right : Option (Grid 12) := box27929_11_gram45_rightRows.map Grid.ofRows
private theorem box27929_11_gram45_right_eq : splitChild? row27929Orientation.signs box27929_11_gram45_run0 0 0 0 7 (120505745619686) true = box27929_11_gram45_right := by decide +kernel

private def box27929_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram45_left.bind (run row27929Orientation.signs 5 0x32102130321021303270))).map Grid.toRows)
private def box27929_11_gram46_run0 : Option (Grid 12) := box27929_11_gram46_run0Rows.map Grid.ofRows
private theorem box27929_11_gram46_run0_eq : (box27929_11_gram45_left.bind (run row27929Orientation.signs 5 0x32102130321021303270)) = box27929_11_gram46_run0 := by decide +kernel

private theorem box27929_11_gram46_run : box27929_11_gram45_left.bind (run row27929Orientation.signs 5 0x32102130321021303270) = box27929_11_gram46_run0 :=
  box27929_11_gram46_run0_eq

private def box27929_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram46_run0 0 0 3 7 (141283457809328) false).map Grid.toRows)
private def box27929_11_gram46_left : Option (Grid 12) := box27929_11_gram46_leftRows.map Grid.ofRows
private theorem box27929_11_gram46_left_eq : splitChild? row27929Orientation.signs box27929_11_gram46_run0 0 0 3 7 (141283457809328) false = box27929_11_gram46_left := by decide +kernel

private def box27929_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_11_gram46_run0 0 0 3 7 (141283457809328) true).map Grid.toRows)
private def box27929_11_gram46_right : Option (Grid 12) := box27929_11_gram46_rightRows.map Grid.ofRows
private theorem box27929_11_gram46_right_eq : splitChild? row27929Orientation.signs box27929_11_gram46_run0 0 0 3 7 (141283457809328) true = box27929_11_gram46_right := by decide +kernel

private def box27929_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram46_left.bind (run row27929Orientation.signs 9 0x32b552b3b2737392523121303297b3879783))).map Grid.toRows)
private def box27929_11_gram47_run0 : Option (Grid 12) := box27929_11_gram47_run0Rows.map Grid.ofRows
private theorem box27929_11_gram47_run0_eq : (box27929_11_gram46_left.bind (run row27929Orientation.signs 9 0x32b552b3b2737392523121303297b3879783)) = box27929_11_gram47_run0 := by decide +kernel

private theorem box27929_11_gram47_run : box27929_11_gram46_left.bind (run row27929Orientation.signs 9 0x32b552b3b2737392523121303297b3879783) = box27929_11_gram47_run0 :=
  box27929_11_gram47_run0_eq

def box27929_11_gram47 : Tree 12 := .close 9 0x32b552b3b2737392523121303297b3879783
private theorem box27929_11_gram47_checked : box27929_11_gram47.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27929_11_gram47_run (by decide +kernel)

private def box27929_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram46_right.bind (run row27929Orientation.signs 3 0x328782933270))).map Grid.toRows)
private def box27929_11_gram48_run0 : Option (Grid 12) := box27929_11_gram48_run0Rows.map Grid.ofRows
private theorem box27929_11_gram48_run0_eq : (box27929_11_gram46_right.bind (run row27929Orientation.signs 3 0x328782933270)) = box27929_11_gram48_run0 := by decide +kernel

private theorem box27929_11_gram48_run : box27929_11_gram46_right.bind (run row27929Orientation.signs 3 0x328782933270) = box27929_11_gram48_run0 :=
  box27929_11_gram48_run0_eq

def box27929_11_gram48 : Tree 12 := .close 3 0x328782933270
private theorem box27929_11_gram48_checked : box27929_11_gram48.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram48_run (by decide +kernel)

def box27929_11_gram46 : Tree 12 := .split 5 0x32102130321021303270 3 7 (141283457809328) box27929_11_gram47 box27929_11_gram48
private theorem box27929_11_gram46_checked : box27929_11_gram46.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram46_run box27929_11_gram46_left_eq box27929_11_gram46_right_eq box27929_11_gram47_checked box27929_11_gram48_checked

private def box27929_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram45_right.bind (run row27929Orientation.signs 4 0x4087809380739072))).map Grid.toRows)
private def box27929_11_gram49_run0 : Option (Grid 12) := box27929_11_gram49_run0Rows.map Grid.ofRows
private theorem box27929_11_gram49_run0_eq : (box27929_11_gram45_right.bind (run row27929Orientation.signs 4 0x4087809380739072)) = box27929_11_gram49_run0 := by decide +kernel

private theorem box27929_11_gram49_run : box27929_11_gram45_right.bind (run row27929Orientation.signs 4 0x4087809380739072) = box27929_11_gram49_run0 :=
  box27929_11_gram49_run0_eq

def box27929_11_gram49 : Tree 12 := .close 4 0x4087809380739072
private theorem box27929_11_gram49_checked : box27929_11_gram49.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram49_run (by decide +kernel)

def box27929_11_gram45 : Tree 12 := .split 1 0x9783 0 7 (120505745619686) box27929_11_gram46 box27929_11_gram49
private theorem box27929_11_gram45_checked : box27929_11_gram45.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27929_11_gram45_run box27929_11_gram45_left_eq box27929_11_gram45_right_eq box27929_11_gram46_checked box27929_11_gram49_checked

private def box27929_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_11_gram44_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_11_gram50_run0 : Option (Grid 12) := box27929_11_gram50_run0Rows.map Grid.ofRows
private theorem box27929_11_gram50_run0_eq : (box27929_11_gram44_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_11_gram50_run0 := by decide +kernel

private theorem box27929_11_gram50_run : box27929_11_gram44_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_11_gram50_run0 :=
  box27929_11_gram50_run0_eq

def box27929_11_gram50 : Tree 12 := .close 1 0x7631
private theorem box27929_11_gram50_checked : box27929_11_gram50.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27929_11_gram50_run (by decide +kernel)

def box27929_11_gram44 : Tree 12 := .split 0 0x0 3 7 (162945331901452) box27929_11_gram45 box27929_11_gram50
private theorem box27929_11_gram44_checked : box27929_11_gram44.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram44_run box27929_11_gram44_left_eq box27929_11_gram44_right_eq box27929_11_gram45_checked box27929_11_gram50_checked

def box27929_11_gram42 : Tree 12 := .split 11 0x70323210213032102130321021303210756371633271 0 7 (97631914600689) box27929_11_gram43 box27929_11_gram44
theorem box27929_11_gram42_checked : box27929_11_gram42.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_11_gram42_run box27929_11_gram42_left_eq box27929_11_gram42_right_eq box27929_11_gram43_checked box27929_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
