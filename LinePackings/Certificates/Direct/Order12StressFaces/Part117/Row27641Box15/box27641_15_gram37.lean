module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15.Bounds

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27641_15_gram37_run : box27641_15_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_15_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_15_gram9_right

private def box27641_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram9_right 0 0 1 9 (93695463457501) false).map Grid.toRows)
private def box27641_15_gram37_left : Option (Grid 12) := box27641_15_gram37_leftRows.map Grid.ofRows
private theorem box27641_15_gram37_left_eq : splitChild? row27641Orientation.signs box27641_15_gram9_right 0 0 1 9 (93695463457501) false = box27641_15_gram37_left := by decide +kernel

private def box27641_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram9_right 0 0 1 9 (93695463457501) true).map Grid.toRows)
private def box27641_15_gram37_right : Option (Grid 12) := box27641_15_gram37_rightRows.map Grid.ofRows
private theorem box27641_15_gram37_right_eq : splitChild? row27641Orientation.signs box27641_15_gram9_right 0 0 1 9 (93695463457501) true = box27641_15_gram37_right := by decide +kernel

private def box27641_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram37_left.bind (run row27641Orientation.signs 21 0x6591956165909650651061a4a1946094a96496a1a6915061a6516051a195a19460945091409196419041))).map Grid.toRows)
private def box27641_15_gram38_run0 : Option (Grid 12) := box27641_15_gram38_run0Rows.map Grid.ofRows
private theorem box27641_15_gram38_run0_eq : (box27641_15_gram37_left.bind (run row27641Orientation.signs 21 0x6591956165909650651061a4a1946094a96496a1a6915061a6516051a195a19460945091409196419041)) = box27641_15_gram38_run0 := by decide +kernel

private theorem box27641_15_gram38_run : box27641_15_gram37_left.bind (run row27641Orientation.signs 21 0x6591956165909650651061a4a1946094a96496a1a6915061a6516051a195a19460945091409196419041) = box27641_15_gram38_run0 :=
  box27641_15_gram38_run0_eq

def box27641_15_gram38 : Tree 12 := .close 21 0x6591956165909650651061a4a1946094a96496a1a6915061a6516051a195a19460945091409196419041
private theorem box27641_15_gram38_checked : box27641_15_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram38_run (by decide +kernel)

private def box27641_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram37_right.bind (run row27641Orientation.signs 5 0x50616094819396b19031))).map Grid.toRows)
private def box27641_15_gram39_run0 : Option (Grid 12) := box27641_15_gram39_run0Rows.map Grid.ofRows
private theorem box27641_15_gram39_run0_eq : (box27641_15_gram37_right.bind (run row27641Orientation.signs 5 0x50616094819396b19031)) = box27641_15_gram39_run0 := by decide +kernel

private theorem box27641_15_gram39_run : box27641_15_gram37_right.bind (run row27641Orientation.signs 5 0x50616094819396b19031) = box27641_15_gram39_run0 :=
  box27641_15_gram39_run0_eq

private def box27641_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram39_run0 0 0 5 9 (-48642777247030) false).map Grid.toRows)
private def box27641_15_gram39_left : Option (Grid 12) := box27641_15_gram39_leftRows.map Grid.ofRows
private theorem box27641_15_gram39_left_eq : splitChild? row27641Orientation.signs box27641_15_gram39_run0 0 0 5 9 (-48642777247030) false = box27641_15_gram39_left := by decide +kernel

private def box27641_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram39_run0 0 0 5 9 (-48642777247030) true).map Grid.toRows)
private def box27641_15_gram39_right : Option (Grid 12) := box27641_15_gram39_rightRows.map Grid.ofRows
private theorem box27641_15_gram39_right_eq : splitChild? row27641Orientation.signs box27641_15_gram39_run0 0 0 5 9 (-48642777247030) true = box27641_15_gram39_right := by decide +kernel

private def box27641_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram39_left.bind (run row27641Orientation.signs 9 0x739897a8a897a051a84186b9b895a1958593))).map Grid.toRows)
private def box27641_15_gram40_run0 : Option (Grid 12) := box27641_15_gram40_run0Rows.map Grid.ofRows
private theorem box27641_15_gram40_run0_eq : (box27641_15_gram39_left.bind (run row27641Orientation.signs 9 0x739897a8a897a051a84186b9b895a1958593)) = box27641_15_gram40_run0 := by decide +kernel

private theorem box27641_15_gram40_run : box27641_15_gram39_left.bind (run row27641Orientation.signs 9 0x739897a8a897a051a84186b9b895a1958593) = box27641_15_gram40_run0 :=
  box27641_15_gram40_run0_eq

private def box27641_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram40_run0 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27641_15_gram40_left : Option (Grid 12) := box27641_15_gram40_leftRows.map Grid.ofRows
private theorem box27641_15_gram40_left_eq : splitChild? row27641Orientation.signs box27641_15_gram40_run0 0 0 1 9 (111548204751174) false = box27641_15_gram40_left := by decide +kernel

private def box27641_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram40_run0 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27641_15_gram40_right : Option (Grid 12) := box27641_15_gram40_rightRows.map Grid.ofRows
private theorem box27641_15_gram40_right_eq : splitChild? row27641Orientation.signs box27641_15_gram40_run0 0 0 1 9 (111548204751174) true = box27641_15_gram40_right := by decide +kernel

private def box27641_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram40_left.bind (run row27641Orientation.signs 29 0xa087a095a96470627681a651612086b971a5b8956094965471937183a691869154918091a84140317598a1958593549381935391439150919031))).map Grid.toRows)
private def box27641_15_gram41_run0 : Option (Grid 12) := box27641_15_gram41_run0Rows.map Grid.ofRows
private theorem box27641_15_gram41_run0_eq : (box27641_15_gram40_left.bind (run row27641Orientation.signs 29 0xa087a095a96470627681a651612086b971a5b8956094965471937183a691869154918091a84140317598a1958593549381935391439150919031)) = box27641_15_gram41_run0 := by decide +kernel

private theorem box27641_15_gram41_run : box27641_15_gram40_left.bind (run row27641Orientation.signs 29 0xa087a095a96470627681a651612086b971a5b8956094965471937183a691869154918091a84140317598a1958593549381935391439150919031) = box27641_15_gram41_run0 :=
  box27641_15_gram41_run0_eq

def box27641_15_gram41 : Tree 12 := .close 29 0xa087a095a96470627681a651612086b971a5b8956094965471937183a691869154918091a84140317598a1958593549381935391439150919031
private theorem box27641_15_gram41_checked : box27641_15_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram41_run (by decide +kernel)

private def box27641_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram40_right.bind (run row27641Orientation.signs 32 0xa2878261a841a290a190a9402130a092a062a69192613261923121606310321060212190a28792b663948691b2618261a6519641864192312160923061203210609496416021216061206094a8414031b1958493819396b186914391a0919031))).map Grid.toRows)
private def box27641_15_gram42_run0 : Option (Grid 12) := box27641_15_gram42_run0Rows.map Grid.ofRows
private theorem box27641_15_gram42_run0_eq : (box27641_15_gram40_right.bind (run row27641Orientation.signs 32 0xa2878261a841a290a190a9402130a092a062a69192613261923121606310321060212190a28792b663948691b2618261a6519641864192312160923061203210609496416021216061206094a8414031b1958493819396b186914391a0919031)) = box27641_15_gram42_run0 := by decide +kernel

private def box27641_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram42_run0.bind (run row27641Orientation.signs 16 0xa2878261a841a290a190a9402130a092a062a691926132619231216063103210))).map Grid.toRows)
private def box27641_15_gram42_run32 : Option (Grid 12) := box27641_15_gram42_run32Rows.map Grid.ofRows
private theorem box27641_15_gram42_run32_eq : (box27641_15_gram42_run0.bind (run row27641Orientation.signs 16 0xa2878261a841a290a190a9402130a092a062a691926132619231216063103210)) = box27641_15_gram42_run32 := by decide +kernel

private theorem box27641_15_gram42_run : box27641_15_gram40_right.bind (run row27641Orientation.signs 48 0xa2878261a841a290a190a9402130a092a062a69192613261923121606310321060212190a28792b663948691b2618261a6519641864192312160923061203210609496416021216061206094a8414031b1958493819396b186914391a0919031) = box27641_15_gram42_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0xa2878261a841a290a190a9402130a092a062a69192613261923121606310321060212190a28792b663948691b2618261a6519641864192312160923061203210609496416021216061206094a8414031b1958493819396b186914391a0919031 box27641_15_gram42_run0_eq (box27641_15_gram42_run32_eq)

def box27641_15_gram42 : Tree 12 := .close 48 0xa2878261a841a290a190a9402130a092a062a69192613261923121606310321060212190a28792b663948691b2618261a6519641864192312160923061203210609496416021216061206094a8414031b1958493819396b186914391a0919031
private theorem box27641_15_gram42_checked : box27641_15_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram42_run (by decide +kernel)

def box27641_15_gram40 : Tree 12 := .split 9 0x739897a8a897a051a84186b9b895a1958593 1 9 (111548204751174) box27641_15_gram41 box27641_15_gram42
private theorem box27641_15_gram40_checked : box27641_15_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27641_15_gram40_run box27641_15_gram40_left_eq box27641_15_gram40_right_eq box27641_15_gram41_checked box27641_15_gram42_checked

private def box27641_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram39_right.bind (run row27641Orientation.signs 21 0x75987398a8976184718386b197a87398a897b895854197a85491a841549086b9b895b195a19585935091))).map Grid.toRows)
private def box27641_15_gram43_run0 : Option (Grid 12) := box27641_15_gram43_run0Rows.map Grid.ofRows
private theorem box27641_15_gram43_run0_eq : (box27641_15_gram39_right.bind (run row27641Orientation.signs 21 0x75987398a8976184718386b197a87398a897b895854197a85491a841549086b9b895b195a19585935091)) = box27641_15_gram43_run0 := by decide +kernel

private theorem box27641_15_gram43_run : box27641_15_gram39_right.bind (run row27641Orientation.signs 21 0x75987398a8976184718386b197a87398a897b895854197a85491a841549086b9b895b195a19585935091) = box27641_15_gram43_run0 :=
  box27641_15_gram43_run0_eq

private def box27641_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram43_run0 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27641_15_gram43_left : Option (Grid 12) := box27641_15_gram43_leftRows.map Grid.ofRows
private theorem box27641_15_gram43_left_eq : splitChild? row27641Orientation.signs box27641_15_gram43_run0 0 0 1 9 (111548204751174) false = box27641_15_gram43_left := by decide +kernel

private def box27641_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram43_run0 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27641_15_gram43_right : Option (Grid 12) := box27641_15_gram43_rightRows.map Grid.ofRows
private theorem box27641_15_gram43_right_eq : splitChild? row27641Orientation.signs box27641_15_gram43_run0 0 0 1 9 (111548204751174) true = box27641_15_gram43_right := by decide +kernel

private def box27641_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram43_left.bind (run row27641Orientation.signs 6 0x619565946194965465915491))).map Grid.toRows)
private def box27641_15_gram44_run0 : Option (Grid 12) := box27641_15_gram44_run0Rows.map Grid.ofRows
private theorem box27641_15_gram44_run0_eq : (box27641_15_gram43_left.bind (run row27641Orientation.signs 6 0x619565946194965465915491)) = box27641_15_gram44_run0 := by decide +kernel

private theorem box27641_15_gram44_run : box27641_15_gram43_left.bind (run row27641Orientation.signs 6 0x619565946194965465915491) = box27641_15_gram44_run0 :=
  box27641_15_gram44_run0_eq

def box27641_15_gram44 : Tree 12 := .close 6 0x619565946194965465915491
private theorem box27641_15_gram44_checked : box27641_15_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27641_15_gram44_run (by decide +kernel)

private def box27641_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573a5a395a9647593a6539781a6816351a341534171a5a19563946194965481937193869154914391))).map Grid.toRows)
private def box27641_15_gram45_run0 : Option (Grid 12) := box27641_15_gram45_run0Rows.map Grid.ofRows
private theorem box27641_15_gram45_run0_eq : (box27641_15_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573a5a395a9647593a6539781a6816351a341534171a5a19563946194965481937193869154914391)) = box27641_15_gram45_run0 := by decide +kernel

private theorem box27641_15_gram45_run : box27641_15_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573a5a395a9647593a6539781a6816351a341534171a5a19563946194965481937193869154914391) = box27641_15_gram45_run0 :=
  box27641_15_gram45_run0_eq

def box27641_15_gram45 : Tree 12 := .close 22 0x938797a573a5a395a9647593a6539781a6816351a341534171a5a19563946194965481937193869154914391
private theorem box27641_15_gram45_checked : box27641_15_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box27641_15_gram45_run (by decide +kernel)

def box27641_15_gram43 : Tree 12 := .split 21 0x75987398a8976184718386b197a87398a897b895854197a85491a841549086b9b895b195a19585935091 1 9 (111548204751174) box27641_15_gram44 box27641_15_gram45
private theorem box27641_15_gram43_checked : box27641_15_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram43_run box27641_15_gram43_left_eq box27641_15_gram43_right_eq box27641_15_gram44_checked box27641_15_gram45_checked

def box27641_15_gram39 : Tree 12 := .split 5 0x50616094819396b19031 5 9 (-48642777247030) box27641_15_gram40 box27641_15_gram43
private theorem box27641_15_gram39_checked : box27641_15_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram39_run box27641_15_gram39_left_eq box27641_15_gram39_right_eq box27641_15_gram40_checked box27641_15_gram43_checked

def box27641_15_gram37 : Tree 12 := .split 0 0x0 1 9 (93695463457501) box27641_15_gram38 box27641_15_gram39
theorem box27641_15_gram37_checked : box27641_15_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_15_gram37_run box27641_15_gram37_left_eq box27641_15_gram37_right_eq box27641_15_gram38_checked box27641_15_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
