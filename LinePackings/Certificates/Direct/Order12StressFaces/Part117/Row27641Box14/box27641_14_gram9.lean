module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

/-! # Gram checks for row 27641 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram8_left.bind (run row27641Orientation.signs 1 0x8531))).map Grid.toRows)
private def box27641_14_gram9_run0 : Option (Grid 12) := box27641_14_gram9_run0Rows.map Grid.ofRows
private theorem box27641_14_gram9_run0_eq : (box27641_14_gram8_left.bind (run row27641Orientation.signs 1 0x8531)) = box27641_14_gram9_run0 := by decide +kernel

private theorem box27641_14_gram9_run : box27641_14_gram8_left.bind (run row27641Orientation.signs 1 0x8531) = box27641_14_gram9_run0 :=
  box27641_14_gram9_run0_eq

private def box27641_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_run0 0 0 5 9 (-66839662210110) false).map Grid.toRows)
private def box27641_14_gram9_left : Option (Grid 12) := box27641_14_gram9_leftRows.map Grid.ofRows
private theorem box27641_14_gram9_left_eq : splitChild? row27641Orientation.signs box27641_14_gram9_run0 0 0 5 9 (-66839662210110) false = box27641_14_gram9_left := by decide +kernel

private def box27641_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_run0 0 0 5 9 (-66839662210110) true).map Grid.toRows)
private def box27641_14_gram9_right : Option (Grid 12) := box27641_14_gram9_rightRows.map Grid.ofRows
private theorem box27641_14_gram9_right_eq : splitChild? row27641Orientation.signs box27641_14_gram9_run0 0 0 5 9 (-66839662210110) true = box27641_14_gram9_right := by decide +kernel

private theorem box27641_14_gram10_run : box27641_14_gram9_left.bind (run row27641Orientation.signs 0 0x0) = box27641_14_gram9_left :=
  run_from_zero row27641Orientation.signs 0 box27641_14_gram9_left

private def box27641_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_left 0 0 1 9 (93251511405726) false).map Grid.toRows)
private def box27641_14_gram10_left : Option (Grid 12) := box27641_14_gram10_leftRows.map Grid.ofRows
private theorem box27641_14_gram10_left_eq : splitChild? row27641Orientation.signs box27641_14_gram9_left 0 0 1 9 (93251511405726) false = box27641_14_gram10_left := by decide +kernel

private def box27641_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_left 0 0 1 9 (93251511405726) true).map Grid.toRows)
private def box27641_14_gram10_right : Option (Grid 12) := box27641_14_gram10_rightRows.map Grid.ofRows
private theorem box27641_14_gram10_right_eq : splitChild? row27641Orientation.signs box27641_14_gram9_left 0 0 1 9 (93251511405726) true = box27641_14_gram10_right := by decide +kernel

private def box27641_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram10_left.bind (run row27641Orientation.signs 11 0x403186b9b8a96394918484934391a051a8419641a194))).map Grid.toRows)
private def box27641_14_gram11_run0 : Option (Grid 12) := box27641_14_gram11_run0Rows.map Grid.ofRows
private theorem box27641_14_gram11_run0_eq : (box27641_14_gram10_left.bind (run row27641Orientation.signs 11 0x403186b9b8a96394918484934391a051a8419641a194)) = box27641_14_gram11_run0 := by decide +kernel

private theorem box27641_14_gram11_run : box27641_14_gram10_left.bind (run row27641Orientation.signs 11 0x403186b9b8a96394918484934391a051a8419641a194) = box27641_14_gram11_run0 :=
  box27641_14_gram11_run0_eq

private def box27641_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram11_run0 0 0 5 9 (-85870312185810) false).map Grid.toRows)
private def box27641_14_gram11_left : Option (Grid 12) := box27641_14_gram11_leftRows.map Grid.ofRows
private theorem box27641_14_gram11_left_eq : splitChild? row27641Orientation.signs box27641_14_gram11_run0 0 0 5 9 (-85870312185810) false = box27641_14_gram11_left := by decide +kernel

private def box27641_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram11_run0 0 0 5 9 (-85870312185810) true).map Grid.toRows)
private def box27641_14_gram11_right : Option (Grid 12) := box27641_14_gram11_rightRows.map Grid.ofRows
private theorem box27641_14_gram11_right_eq : splitChild? row27641Orientation.signs box27641_14_gram11_run0 0 0 5 9 (-85870312185810) true = box27641_14_gram11_right := by decide +kernel

private theorem box27641_14_gram12_run : box27641_14_gram11_left.bind (run row27641Orientation.signs 0 0x0) = box27641_14_gram11_left :=
  run_from_zero row27641Orientation.signs 0 box27641_14_gram11_left

private def box27641_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram11_left 0 0 1 9 (76083487683194) false).map Grid.toRows)
private def box27641_14_gram12_left : Option (Grid 12) := box27641_14_gram12_leftRows.map Grid.ofRows
private theorem box27641_14_gram12_left_eq : splitChild? row27641Orientation.signs box27641_14_gram11_left 0 0 1 9 (76083487683194) false = box27641_14_gram12_left := by decide +kernel

private def box27641_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram11_left 0 0 1 9 (76083487683194) true).map Grid.toRows)
private def box27641_14_gram12_right : Option (Grid 12) := box27641_14_gram12_rightRows.map Grid.ofRows
private theorem box27641_14_gram12_right_eq : splitChild? row27641Orientation.signs box27641_14_gram11_left 0 0 1 9 (76083487683194) true = box27641_14_gram12_right := by decide +kernel

private def box27641_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram12_left.bind (run row27641Orientation.signs 32 0x312021a9a2873265a964a653a69165915391926182615261a841a3412160965092306120321092b686946094968491848654a15465b3849386918591549153914391b26160515490216063948194609491848593849353914391509196419041))).map Grid.toRows)
private def box27641_14_gram13_run0 : Option (Grid 12) := box27641_14_gram13_run0Rows.map Grid.ofRows
private theorem box27641_14_gram13_run0_eq : (box27641_14_gram12_left.bind (run row27641Orientation.signs 32 0x312021a9a2873265a964a653a69165915391926182615261a841a3412160965092306120321092b686946094968491848654a15465b3849386918591549153914391b26160515490216063948194609491848593849353914391509196419041)) = box27641_14_gram13_run0 := by decide +kernel

private def box27641_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram13_run0.bind (run row27641Orientation.signs 16 0x312021a9a2873265a964a653a69165915391926182615261a841a34121609650))).map Grid.toRows)
private def box27641_14_gram13_run32 : Option (Grid 12) := box27641_14_gram13_run32Rows.map Grid.ofRows
private theorem box27641_14_gram13_run32_eq : (box27641_14_gram13_run0.bind (run row27641Orientation.signs 16 0x312021a9a2873265a964a653a69165915391926182615261a841a34121609650)) = box27641_14_gram13_run32 := by decide +kernel

private theorem box27641_14_gram13_run : box27641_14_gram12_left.bind (run row27641Orientation.signs 48 0x312021a9a2873265a964a653a69165915391926182615261a841a3412160965092306120321092b686946094968491848654a15465b3849386918591549153914391b26160515490216063948194609491848593849353914391509196419041) = box27641_14_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0x312021a9a2873265a964a653a69165915391926182615261a841a3412160965092306120321092b686946094968491848654a15465b3849386918591549153914391b26160515490216063948194609491848593849353914391509196419041 box27641_14_gram13_run0_eq (box27641_14_gram13_run32_eq)

def box27641_14_gram13 : Tree 12 := .close 48 0x312021a9a2873265a964a653a69165915391926182615261a841a3412160965092306120321092b686946094968491848654a15465b3849386918591549153914391b26160515490216063948194609491848593849353914391509196419041
private theorem box27641_14_gram13_checked : box27641_14_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram13_run (by decide +kernel)

private def box27641_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram12_right.bind (run row27641Orientation.signs 18 0x71837398a89797a8a89797a8a89750a997a88491a0918091a8414031a195819343919031))).map Grid.toRows)
private def box27641_14_gram14_run0 : Option (Grid 12) := box27641_14_gram14_run0Rows.map Grid.ofRows
private theorem box27641_14_gram14_run0_eq : (box27641_14_gram12_right.bind (run row27641Orientation.signs 18 0x71837398a89797a8a89797a8a89750a997a88491a0918091a8414031a195819343919031)) = box27641_14_gram14_run0 := by decide +kernel

private theorem box27641_14_gram14_run : box27641_14_gram12_right.bind (run row27641Orientation.signs 18 0x71837398a89797a8a89797a8a89750a997a88491a0918091a8414031a195819343919031) = box27641_14_gram14_run0 :=
  box27641_14_gram14_run0_eq

private def box27641_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram14_run0 0 0 5 9 (-95385637173660) false).map Grid.toRows)
private def box27641_14_gram14_left : Option (Grid 12) := box27641_14_gram14_leftRows.map Grid.ofRows
private theorem box27641_14_gram14_left_eq : splitChild? row27641Orientation.signs box27641_14_gram14_run0 0 0 5 9 (-95385637173660) false = box27641_14_gram14_left := by decide +kernel

private def box27641_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram14_run0 0 0 5 9 (-95385637173660) true).map Grid.toRows)
private def box27641_14_gram14_right : Option (Grid 12) := box27641_14_gram14_rightRows.map Grid.ofRows
private theorem box27641_14_gram14_right_eq : splitChild? row27641Orientation.signs box27641_14_gram14_run0 0 0 5 9 (-95385637173660) true = box27641_14_gram14_right := by decide +kernel

private def box27641_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram14_left.bind (run row27641Orientation.signs 5 0x85a971a5a84175a9a195))).map Grid.toRows)
private def box27641_14_gram15_run0 : Option (Grid 12) := box27641_14_gram15_run0Rows.map Grid.ofRows
private theorem box27641_14_gram15_run0_eq : (box27641_14_gram14_left.bind (run row27641Orientation.signs 5 0x85a971a5a84175a9a195)) = box27641_14_gram15_run0 := by decide +kernel

private theorem box27641_14_gram15_run : box27641_14_gram14_left.bind (run row27641Orientation.signs 5 0x85a971a5a84175a9a195) = box27641_14_gram15_run0 :=
  box27641_14_gram15_run0_eq

private def box27641_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram15_run0 0 0 1 9 (84667499544460) false).map Grid.toRows)
private def box27641_14_gram15_left : Option (Grid 12) := box27641_14_gram15_leftRows.map Grid.ofRows
private theorem box27641_14_gram15_left_eq : splitChild? row27641Orientation.signs box27641_14_gram15_run0 0 0 1 9 (84667499544460) false = box27641_14_gram15_left := by decide +kernel

private def box27641_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram15_run0 0 0 1 9 (84667499544460) true).map Grid.toRows)
private def box27641_14_gram15_right : Option (Grid 12) := box27641_14_gram15_rightRows.map Grid.ofRows
private theorem box27641_14_gram15_right_eq : splitChild? row27641Orientation.signs box27641_14_gram15_run0 0 0 1 9 (84667499544460) true = box27641_14_gram15_right := by decide +kernel

private def box27641_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram15_left.bind (run row27641Orientation.signs 32 0xa08770627681a8417190612097a871a56094965486547062869185918491549180917681612075a8759860948654859354938193869185918491549153914391a09196419031))).map Grid.toRows)
private def box27641_14_gram16_run0 : Option (Grid 12) := box27641_14_gram16_run0Rows.map Grid.ofRows
private theorem box27641_14_gram16_run0_eq : (box27641_14_gram15_left.bind (run row27641Orientation.signs 32 0xa08770627681a8417190612097a871a56094965486547062869185918491549180917681612075a8759860948654859354938193869185918491549153914391a09196419031)) = box27641_14_gram16_run0 := by decide +kernel

private def box27641_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram16_run0.bind (run row27641Orientation.signs 3 0xa08770627681))).map Grid.toRows)
private def box27641_14_gram16_run32 : Option (Grid 12) := box27641_14_gram16_run32Rows.map Grid.ofRows
private theorem box27641_14_gram16_run32_eq : (box27641_14_gram16_run0.bind (run row27641Orientation.signs 3 0xa08770627681)) = box27641_14_gram16_run32 := by decide +kernel

private theorem box27641_14_gram16_run : box27641_14_gram15_left.bind (run row27641Orientation.signs 35 0xa08770627681a8417190612097a871a56094965486547062869185918491549180917681612075a8759860948654859354938193869185918491549153914391a09196419031) = box27641_14_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 3 0xa08770627681a8417190612097a871a56094965486547062869185918491549180917681612075a8759860948654859354938193869185918491549153914391a09196419031 box27641_14_gram16_run0_eq (box27641_14_gram16_run32_eq)

def box27641_14_gram16 : Tree 12 := .close 35 0xa08770627681a8417190612097a871a56094965486547062869185918491549180917681612075a8759860948654859354938193869185918491549153914391a09196419031
private theorem box27641_14_gram16_checked : box27641_14_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram16_run (by decide +kernel)

private def box27641_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram15_right.bind (run row27641Orientation.signs 29 0xa08770627681a841864171a997a870a8a897a98761a46094a6b3a69186918491a09180919781a841a3414031a195639481937193439196419031))).map Grid.toRows)
private def box27641_14_gram17_run0 : Option (Grid 12) := box27641_14_gram17_run0Rows.map Grid.ofRows
private theorem box27641_14_gram17_run0_eq : (box27641_14_gram15_right.bind (run row27641Orientation.signs 29 0xa08770627681a841864171a997a870a8a897a98761a46094a6b3a69186918491a09180919781a841a3414031a195639481937193439196419031)) = box27641_14_gram17_run0 := by decide +kernel

private theorem box27641_14_gram17_run : box27641_14_gram15_right.bind (run row27641Orientation.signs 29 0xa08770627681a841864171a997a870a8a897a98761a46094a6b3a69186918491a09180919781a841a3414031a195639481937193439196419031) = box27641_14_gram17_run0 :=
  box27641_14_gram17_run0_eq

def box27641_14_gram17 : Tree 12 := .close 29 0xa08770627681a841864171a997a870a8a897a98761a46094a6b3a69186918491a09180919781a841a3414031a195639481937193439196419031
private theorem box27641_14_gram17_checked : box27641_14_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram17_run (by decide +kernel)

def box27641_14_gram15 : Tree 12 := .split 5 0x85a971a5a84175a9a195 1 9 (84667499544460) box27641_14_gram16 box27641_14_gram17
private theorem box27641_14_gram15_checked : box27641_14_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram15_run box27641_14_gram15_left_eq box27641_14_gram15_right_eq box27641_14_gram16_checked box27641_14_gram17_checked

private def box27641_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram14_right.bind (run row27641Orientation.signs 32 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b370628691768196517190612071a563946094706286917681965175a8a89771a565b38691612097a875a87598639460949654865485915491a8415490b395a195859353915091))).map Grid.toRows)
private def box27641_14_gram18_run0 : Option (Grid 12) := box27641_14_gram18_run0Rows.map Grid.ofRows
private theorem box27641_14_gram18_run0_eq : (box27641_14_gram14_right.bind (run row27641Orientation.signs 32 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b370628691768196517190612071a563946094706286917681965175a8a89771a565b38691612097a875a87598639460949654865485915491a8415490b395a195859353915091)) = box27641_14_gram18_run0 := by decide +kernel

private def box27641_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram18_run0.bind (run row27641Orientation.signs 32 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b3706286917681))).map Grid.toRows)
private def box27641_14_gram18_run32 : Option (Grid 12) := box27641_14_gram18_run32Rows.map Grid.ofRows
private theorem box27641_14_gram18_run32_eq : (box27641_14_gram18_run0.bind (run row27641Orientation.signs 32 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b3706286917681)) = box27641_14_gram18_run32 := by decide +kernel

private def box27641_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram18_run32.bind (run row27641Orientation.signs 29 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8))).map Grid.toRows)
private def box27641_14_gram18_run64 : Option (Grid 12) := box27641_14_gram18_run64Rows.map Grid.ofRows
private theorem box27641_14_gram18_run64_eq : (box27641_14_gram18_run32.bind (run row27641Orientation.signs 29 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8)) = box27641_14_gram18_run64 := by decide +kernel

private theorem box27641_14_gram18_run : box27641_14_gram14_right.bind (run row27641Orientation.signs 93 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b370628691768196517190612071a563946094706286917681965175a8a89771a565b38691612097a875a87598639460949654865485915491a8415490b395a195859353915091) = box27641_14_gram18_run64 :=
  run_from_eq row27641Orientation.signs 32 61 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b370628691768196517190612071a563946094706286917681965175a8a89771a565b38691612097a875a87598639460949654865485915491a8415490b395a195859353915091 box27641_14_gram18_run0_eq (run_from_eq row27641Orientation.signs 32 29 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b3706286917681 box27641_14_gram18_run32_eq (box27641_14_gram18_run64_eq))

def box27641_14_gram18 : Tree 12 := .close 93 0x408774a5706276817481867175a054a075907190762075a971a970a950a997a8a897a087706297817681a841a1907190a94071bab7a970a997a8a897a087ba95b16570627681a841a1907190a94097a8a08770627681a841a1907190a9406120a0876094706286917681965171906120609465b370628691768196517190612071a563946094706286917681965175a8a89771a565b38691612097a875a87598639460949654865485915491a8415490b395a195859353915091
private theorem box27641_14_gram18_checked : box27641_14_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram18_run (by decide +kernel)

def box27641_14_gram14 : Tree 12 := .split 18 0x71837398a89797a8a89797a8a89750a997a88491a0918091a8414031a195819343919031 5 9 (-95385637173660) box27641_14_gram15 box27641_14_gram18
private theorem box27641_14_gram14_checked : box27641_14_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram14_run box27641_14_gram14_left_eq box27641_14_gram14_right_eq box27641_14_gram15_checked box27641_14_gram18_checked

def box27641_14_gram12 : Tree 12 := .split 0 0x0 1 9 (76083487683194) box27641_14_gram13 box27641_14_gram14
private theorem box27641_14_gram12_checked : box27641_14_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram12_run box27641_14_gram12_left_eq box27641_14_gram12_right_eq box27641_14_gram13_checked box27641_14_gram14_checked

private def box27641_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram11_right.bind (run row27641Orientation.signs 5 0x739897a8a89765b9a195))).map Grid.toRows)
private def box27641_14_gram19_run0 : Option (Grid 12) := box27641_14_gram19_run0Rows.map Grid.ofRows
private theorem box27641_14_gram19_run0_eq : (box27641_14_gram11_right.bind (run row27641Orientation.signs 5 0x739897a8a89765b9a195)) = box27641_14_gram19_run0 := by decide +kernel

private theorem box27641_14_gram19_run : box27641_14_gram11_right.bind (run row27641Orientation.signs 5 0x739897a8a89765b9a195) = box27641_14_gram19_run0 :=
  box27641_14_gram19_run0_eq

private def box27641_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram19_run0 0 0 1 9 (76083487683194) false).map Grid.toRows)
private def box27641_14_gram19_left : Option (Grid 12) := box27641_14_gram19_leftRows.map Grid.ofRows
private theorem box27641_14_gram19_left_eq : splitChild? row27641Orientation.signs box27641_14_gram19_run0 0 0 1 9 (76083487683194) false = box27641_14_gram19_left := by decide +kernel

private def box27641_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram19_run0 0 0 1 9 (76083487683194) true).map Grid.toRows)
private def box27641_14_gram19_right : Option (Grid 12) := box27641_14_gram19_rightRows.map Grid.ofRows
private theorem box27641_14_gram19_right_eq : splitChild? row27641Orientation.signs box27641_14_gram19_run0 0 0 1 9 (76083487683194) true = box27641_14_gram19_right := by decide +kernel

private def box27641_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram19_left.bind (run row27641Orientation.signs 11 0x65106095609465b36591639153915091409196419041))).map Grid.toRows)
private def box27641_14_gram20_run0 : Option (Grid 12) := box27641_14_gram20_run0Rows.map Grid.ofRows
private theorem box27641_14_gram20_run0_eq : (box27641_14_gram19_left.bind (run row27641Orientation.signs 11 0x65106095609465b36591639153915091409196419041)) = box27641_14_gram20_run0 := by decide +kernel

private theorem box27641_14_gram20_run : box27641_14_gram19_left.bind (run row27641Orientation.signs 11 0x65106095609465b36591639153915091409196419041) = box27641_14_gram20_run0 :=
  box27641_14_gram20_run0_eq

def box27641_14_gram20 : Tree 12 := .close 11 0x65106095609465b36591639153915091409196419041
private theorem box27641_14_gram20_checked : box27641_14_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram20_run (by decide +kernel)

private def box27641_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram19_right.bind (run row27641Orientation.signs 32 0xa950a94050a9a08770627681a841a1907190a897a08771a5706286917681612097a8759871a5609496548654718386918591849154918091a841549096507598609465b3859381935391a09150919031))).map Grid.toRows)
private def box27641_14_gram21_run0 : Option (Grid 12) := box27641_14_gram21_run0Rows.map Grid.ofRows
private theorem box27641_14_gram21_run0_eq : (box27641_14_gram19_right.bind (run row27641Orientation.signs 32 0xa950a94050a9a08770627681a841a1907190a897a08771a5706286917681612097a8759871a5609496548654718386918591849154918091a841549096507598609465b3859381935391a09150919031)) = box27641_14_gram21_run0 := by decide +kernel

private def box27641_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram21_run0.bind (run row27641Orientation.signs 8 0xa950a94050a9a08770627681a841a190))).map Grid.toRows)
private def box27641_14_gram21_run32 : Option (Grid 12) := box27641_14_gram21_run32Rows.map Grid.ofRows
private theorem box27641_14_gram21_run32_eq : (box27641_14_gram21_run0.bind (run row27641Orientation.signs 8 0xa950a94050a9a08770627681a841a190)) = box27641_14_gram21_run32 := by decide +kernel

private theorem box27641_14_gram21_run : box27641_14_gram19_right.bind (run row27641Orientation.signs 40 0xa950a94050a9a08770627681a841a1907190a897a08771a5706286917681612097a8759871a5609496548654718386918591849154918091a841549096507598609465b3859381935391a09150919031) = box27641_14_gram21_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0xa950a94050a9a08770627681a841a1907190a897a08771a5706286917681612097a8759871a5609496548654718386918591849154918091a841549096507598609465b3859381935391a09150919031 box27641_14_gram21_run0_eq (box27641_14_gram21_run32_eq)

def box27641_14_gram21 : Tree 12 := .close 40 0xa950a94050a9a08770627681a841a1907190a897a08771a5706286917681612097a8759871a5609496548654718386918591849154918091a841549096507598609465b3859381935391a09150919031
private theorem box27641_14_gram21_checked : box27641_14_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram21_run (by decide +kernel)

def box27641_14_gram19 : Tree 12 := .split 5 0x739897a8a89765b9a195 1 9 (76083487683194) box27641_14_gram20 box27641_14_gram21
private theorem box27641_14_gram19_checked : box27641_14_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram19_run box27641_14_gram19_left_eq box27641_14_gram19_right_eq box27641_14_gram20_checked box27641_14_gram21_checked

def box27641_14_gram11 : Tree 12 := .split 11 0x403186b9b8a96394918484934391a051a8419641a194 5 9 (-85870312185810) box27641_14_gram12 box27641_14_gram19
private theorem box27641_14_gram11_checked : box27641_14_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram11_run box27641_14_gram11_left_eq box27641_14_gram11_right_eq box27641_14_gram12_checked box27641_14_gram19_checked

private def box27641_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a195819396b1))).map Grid.toRows)
private def box27641_14_gram22_run0 : Option (Grid 12) := box27641_14_gram22_run0Rows.map Grid.ofRows
private theorem box27641_14_gram22_run0_eq : (box27641_14_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a195819396b1)) = box27641_14_gram22_run0 := by decide +kernel

private theorem box27641_14_gram22_run : box27641_14_gram10_right.bind (run row27641Orientation.signs 8 0x7183739897a8a051a841a195819396b1) = box27641_14_gram22_run0 :=
  box27641_14_gram22_run0_eq

private def box27641_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram22_run0 0 0 5 9 (-85870312185810) false).map Grid.toRows)
private def box27641_14_gram22_left : Option (Grid 12) := box27641_14_gram22_leftRows.map Grid.ofRows
private theorem box27641_14_gram22_left_eq : splitChild? row27641Orientation.signs box27641_14_gram22_run0 0 0 5 9 (-85870312185810) false = box27641_14_gram22_left := by decide +kernel

private def box27641_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram22_run0 0 0 5 9 (-85870312185810) true).map Grid.toRows)
private def box27641_14_gram22_right : Option (Grid 12) := box27641_14_gram22_rightRows.map Grid.ofRows
private theorem box27641_14_gram22_right_eq : splitChild? row27641Orientation.signs box27641_14_gram22_run0 0 0 5 9 (-85870312185810) true = box27641_14_gram22_right := by decide +kernel

private def box27641_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram22_left.bind (run row27641Orientation.signs 6 0x86b9b8a971a5a84175a9a195))).map Grid.toRows)
private def box27641_14_gram23_run0 : Option (Grid 12) := box27641_14_gram23_run0Rows.map Grid.ofRows
private theorem box27641_14_gram23_run0_eq : (box27641_14_gram22_left.bind (run row27641Orientation.signs 6 0x86b9b8a971a5a84175a9a195)) = box27641_14_gram23_run0 := by decide +kernel

private theorem box27641_14_gram23_run : box27641_14_gram22_left.bind (run row27641Orientation.signs 6 0x86b9b8a971a5a84175a9a195) = box27641_14_gram23_run0 :=
  box27641_14_gram23_run0_eq

private def box27641_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram23_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27641_14_gram23_left : Option (Grid 12) := box27641_14_gram23_leftRows.map Grid.ofRows
private theorem box27641_14_gram23_left_eq : splitChild? row27641Orientation.signs box27641_14_gram23_run0 0 0 1 9 (111339933914586) false = box27641_14_gram23_left := by decide +kernel

private def box27641_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram23_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27641_14_gram23_right : Option (Grid 12) := box27641_14_gram23_rightRows.map Grid.ofRows
private theorem box27641_14_gram23_right_eq : splitChild? row27641Orientation.signs box27641_14_gram23_run0 0 0 1 9 (111339933914586) true = box27641_14_gram23_right := by decide +kernel

private def box27641_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram23_left.bind (run row27641Orientation.signs 19 0x719397a87398a89797a8a897a940b8a9609486918091a051a841403181934391a09150919031))).map Grid.toRows)
private def box27641_14_gram24_run0 : Option (Grid 12) := box27641_14_gram24_run0Rows.map Grid.ofRows
private theorem box27641_14_gram24_run0_eq : (box27641_14_gram23_left.bind (run row27641Orientation.signs 19 0x719397a87398a89797a8a897a940b8a9609486918091a051a841403181934391a09150919031)) = box27641_14_gram24_run0 := by decide +kernel

private theorem box27641_14_gram24_run : box27641_14_gram23_left.bind (run row27641Orientation.signs 19 0x719397a87398a89797a8a897a940b8a9609486918091a051a841403181934391a09150919031) = box27641_14_gram24_run0 :=
  box27641_14_gram24_run0_eq

private def box27641_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram24_run0 0 0 5 9 (-95385637173660) false).map Grid.toRows)
private def box27641_14_gram24_left : Option (Grid 12) := box27641_14_gram24_leftRows.map Grid.ofRows
private theorem box27641_14_gram24_left_eq : splitChild? row27641Orientation.signs box27641_14_gram24_run0 0 0 5 9 (-95385637173660) false = box27641_14_gram24_left := by decide +kernel

private def box27641_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram24_run0 0 0 5 9 (-95385637173660) true).map Grid.toRows)
private def box27641_14_gram24_right : Option (Grid 12) := box27641_14_gram24_rightRows.map Grid.ofRows
private theorem box27641_14_gram24_right_eq : splitChild? row27641Orientation.signs box27641_14_gram24_run0 0 0 5 9 (-95385637173660) true = box27641_14_gram24_right := by decide +kernel

private def box27641_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186717130762073a970a971a87398a8976094706296b197817681a94071bab7a9b1a997a8ba9586b1a051a841a341a940b195a195a0955091))).map Grid.toRows)
private def box27641_14_gram25_run0 : Option (Grid 12) := box27641_14_gram25_run0Rows.map Grid.ofRows
private theorem box27641_14_gram25_run0_eq : (box27641_14_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186717130762073a970a971a87398a8976094706296b197817681a94071bab7a9b1a997a8ba9586b1a051a841a341a940b195a195a0955091)) = box27641_14_gram25_run0 := by decide +kernel

private theorem box27641_14_gram25_run : box27641_14_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186717130762073a970a971a87398a8976094706296b197817681a94071bab7a9b1a997a8ba9586b1a051a841a341a940b195a195a0955091) = box27641_14_gram25_run0 :=
  box27641_14_gram25_run0_eq

def box27641_14_gram25 : Tree 12 := .close 30 0x7062768186717130762073a970a971a87398a8976094706296b197817681a94071bab7a9b1a997a8ba9586b1a051a841a341a940b195a195a0955091
private theorem box27641_14_gram25_checked : box27641_14_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram25_run (by decide +kernel)

private def box27641_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram24_right.bind (run row27641Orientation.signs 32 0x7062768186717130762071a970a9706297817681a94071a9a0877193706297817681762171a973987193978171bab7a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195))).map Grid.toRows)
private def box27641_14_gram26_run0 : Option (Grid 12) := box27641_14_gram26_run0Rows.map Grid.ofRows
private theorem box27641_14_gram26_run0_eq : (box27641_14_gram24_right.bind (run row27641Orientation.signs 32 0x7062768186717130762071a970a9706297817681a94071a9a0877193706297817681762171a973987193978171bab7a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195)) = box27641_14_gram26_run0 := by decide +kernel

private def box27641_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram26_run0.bind (run row27641Orientation.signs 10 0x7062768186717130762071a970a9706297817681))).map Grid.toRows)
private def box27641_14_gram26_run32 : Option (Grid 12) := box27641_14_gram26_run32Rows.map Grid.ofRows
private theorem box27641_14_gram26_run32_eq : (box27641_14_gram26_run0.bind (run row27641Orientation.signs 10 0x7062768186717130762071a970a9706297817681)) = box27641_14_gram26_run32 := by decide +kernel

private theorem box27641_14_gram26_run : box27641_14_gram24_right.bind (run row27641Orientation.signs 42 0x7062768186717130762071a970a9706297817681a94071a9a0877193706297817681762171a973987193978171bab7a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195) = box27641_14_gram26_run32 :=
  run_from_eq row27641Orientation.signs 32 10 0x7062768186717130762071a970a9706297817681a94071a9a0877193706297817681762171a973987193978171bab7a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195 box27641_14_gram26_run0_eq (box27641_14_gram26_run32_eq)

def box27641_14_gram26 : Tree 12 := .close 42 0x7062768186717130762071a970a9706297817681a94071a9a0877193706297817681762171a973987193978171bab7a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195
private theorem box27641_14_gram26_checked : box27641_14_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram26_run (by decide +kernel)

def box27641_14_gram24 : Tree 12 := .split 19 0x719397a87398a89797a8a897a940b8a9609486918091a051a841403181934391a09150919031 5 9 (-95385637173660) box27641_14_gram25 box27641_14_gram26
private theorem box27641_14_gram24_checked : box27641_14_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram24_run box27641_14_gram24_left_eq box27641_14_gram24_right_eq box27641_14_gram25_checked box27641_14_gram26_checked

private def box27641_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram23_right.bind (run row27641Orientation.signs 23 0x706276b16120b7a971a970a997a8a897a987ba956094965454a1a8414031b195a195849381934391a091a9519031))).map Grid.toRows)
private def box27641_14_gram27_run0 : Option (Grid 12) := box27641_14_gram27_run0Rows.map Grid.ofRows
private theorem box27641_14_gram27_run0_eq : (box27641_14_gram23_right.bind (run row27641Orientation.signs 23 0x706276b16120b7a971a970a997a8a897a987ba956094965454a1a8414031b195a195849381934391a091a9519031)) = box27641_14_gram27_run0 := by decide +kernel

private theorem box27641_14_gram27_run : box27641_14_gram23_right.bind (run row27641Orientation.signs 23 0x706276b16120b7a971a970a997a8a897a987ba956094965454a1a8414031b195a195849381934391a091a9519031) = box27641_14_gram27_run0 :=
  box27641_14_gram27_run0_eq

def box27641_14_gram27 : Tree 12 := .close 23 0x706276b16120b7a971a970a997a8a897a987ba956094965454a1a8414031b195a195849381934391a091a9519031
private theorem box27641_14_gram27_checked : box27641_14_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram27_run (by decide +kernel)

def box27641_14_gram23 : Tree 12 := .split 6 0x86b9b8a971a5a84175a9a195 1 9 (111339933914586) box27641_14_gram24 box27641_14_gram27
private theorem box27641_14_gram23_checked : box27641_14_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram23_run box27641_14_gram23_left_eq box27641_14_gram23_right_eq box27641_14_gram24_checked box27641_14_gram27_checked

private def box27641_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram22_right.bind (run row27641Orientation.signs 9 0x7398a89797a8a89797a8a897b895a1958593))).map Grid.toRows)
private def box27641_14_gram28_run0 : Option (Grid 12) := box27641_14_gram28_run0Rows.map Grid.ofRows
private theorem box27641_14_gram28_run0_eq : (box27641_14_gram22_right.bind (run row27641Orientation.signs 9 0x7398a89797a8a89797a8a897b895a1958593)) = box27641_14_gram28_run0 := by decide +kernel

private theorem box27641_14_gram28_run : box27641_14_gram22_right.bind (run row27641Orientation.signs 9 0x7398a89797a8a89797a8a897b895a1958593) = box27641_14_gram28_run0 :=
  box27641_14_gram28_run0_eq

private def box27641_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram28_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27641_14_gram28_left : Option (Grid 12) := box27641_14_gram28_leftRows.map Grid.ofRows
private theorem box27641_14_gram28_left_eq : splitChild? row27641Orientation.signs box27641_14_gram28_run0 0 0 1 9 (111339933914586) false = box27641_14_gram28_left := by decide +kernel

private def box27641_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram28_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27641_14_gram28_right : Option (Grid 12) := box27641_14_gram28_rightRows.map Grid.ofRows
private theorem box27641_14_gram28_right_eq : splitChild? row27641Orientation.signs box27641_14_gram28_run0 0 0 1 9 (111339933914586) true = box27641_14_gram28_right := by decide +kernel

private def box27641_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram28_left.bind (run row27641Orientation.signs 9 0x719397a88091a841403181934391a0919031))).map Grid.toRows)
private def box27641_14_gram29_run0 : Option (Grid 12) := box27641_14_gram29_run0Rows.map Grid.ofRows
private theorem box27641_14_gram29_run0_eq : (box27641_14_gram28_left.bind (run row27641Orientation.signs 9 0x719397a88091a841403181934391a0919031)) = box27641_14_gram29_run0 := by decide +kernel

private theorem box27641_14_gram29_run : box27641_14_gram28_left.bind (run row27641Orientation.signs 9 0x719397a88091a841403181934391a0919031) = box27641_14_gram29_run0 :=
  box27641_14_gram29_run0_eq

private def box27641_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram29_run0 0 0 5 9 (-76354987197960) false).map Grid.toRows)
private def box27641_14_gram29_left : Option (Grid 12) := box27641_14_gram29_leftRows.map Grid.ofRows
private theorem box27641_14_gram29_left_eq : splitChild? row27641Orientation.signs box27641_14_gram29_run0 0 0 5 9 (-76354987197960) false = box27641_14_gram29_left := by decide +kernel

private def box27641_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram29_run0 0 0 5 9 (-76354987197960) true).map Grid.toRows)
private def box27641_14_gram29_right : Option (Grid 12) := box27641_14_gram29_rightRows.map Grid.ofRows
private theorem box27641_14_gram29_right_eq : splitChild? row27641Orientation.signs box27641_14_gram29_run0 0 0 5 9 (-76354987197960) true = box27641_14_gram29_right := by decide +kernel

private def box27641_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195))).map Grid.toRows)
private def box27641_14_gram30_run0 : Option (Grid 12) := box27641_14_gram30_run0Rows.map Grid.ofRows
private theorem box27641_14_gram30_run0_eq : (box27641_14_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195)) = box27641_14_gram30_run0 := by decide +kernel

private theorem box27641_14_gram30_run : box27641_14_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195) = box27641_14_gram30_run0 :=
  box27641_14_gram30_run0_eq

private def box27641_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram30_run0 0 0 1 9 (102295722660156) false).map Grid.toRows)
private def box27641_14_gram30_left : Option (Grid 12) := box27641_14_gram30_leftRows.map Grid.ofRows
private theorem box27641_14_gram30_left_eq : splitChild? row27641Orientation.signs box27641_14_gram30_run0 0 0 1 9 (102295722660156) false = box27641_14_gram30_left := by decide +kernel

private def box27641_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram30_run0 0 0 1 9 (102295722660156) true).map Grid.toRows)
private def box27641_14_gram30_right : Option (Grid 12) := box27641_14_gram30_rightRows.map Grid.ofRows
private theorem box27641_14_gram30_right_eq : splitChild? row27641Orientation.signs box27641_14_gram30_run0 0 0 1 9 (102295722660156) true = box27641_14_gram30_right := by decide +kernel

private def box27641_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram30_left.bind (run row27641Orientation.signs 32 0x40a550a4a092926192312160923061203210a987a287609496545491928182616051a84186414031218021606120609496548493549381938691549153914391809150919031))).map Grid.toRows)
private def box27641_14_gram31_run0 : Option (Grid 12) := box27641_14_gram31_run0Rows.map Grid.ofRows
private theorem box27641_14_gram31_run0_eq : (box27641_14_gram30_left.bind (run row27641Orientation.signs 32 0x40a550a4a092926192312160923061203210a987a287609496545491928182616051a84186414031218021606120609496548493549381938691549153914391809150919031)) = box27641_14_gram31_run0 := by decide +kernel

private def box27641_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram31_run0.bind (run row27641Orientation.signs 3 0x40a550a4a092))).map Grid.toRows)
private def box27641_14_gram31_run32 : Option (Grid 12) := box27641_14_gram31_run32Rows.map Grid.ofRows
private theorem box27641_14_gram31_run32_eq : (box27641_14_gram31_run0.bind (run row27641Orientation.signs 3 0x40a550a4a092)) = box27641_14_gram31_run32 := by decide +kernel

private theorem box27641_14_gram31_run : box27641_14_gram30_left.bind (run row27641Orientation.signs 35 0x40a550a4a092926192312160923061203210a987a287609496545491928182616051a84186414031218021606120609496548493549381938691549153914391809150919031) = box27641_14_gram31_run32 :=
  run_from_eq row27641Orientation.signs 32 3 0x40a550a4a092926192312160923061203210a987a287609496545491928182616051a84186414031218021606120609496548493549381938691549153914391809150919031 box27641_14_gram31_run0_eq (box27641_14_gram31_run32_eq)

def box27641_14_gram31 : Tree 12 := .close 35 0x40a550a4a092926192312160923061203210a987a287609496545491928182616051a84186414031218021606120609496548493549381938691549153914391809150919031
private theorem box27641_14_gram31_checked : box27641_14_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram31_run (by decide +kernel)

private def box27641_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a098a98771a56094a84140317598a19586548593849354938193719396b18691549153914391))).map Grid.toRows)
private def box27641_14_gram32_run0 : Option (Grid 12) := box27641_14_gram32_run0Rows.map Grid.ofRows
private theorem box27641_14_gram32_run0_eq : (box27641_14_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a098a98771a56094a84140317598a19586548593849354938193719396b18691549153914391)) = box27641_14_gram32_run0 := by decide +kernel

private theorem box27641_14_gram32_run : box27641_14_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a098a98771a56094a84140317598a19586548593849354938193719396b18691549153914391) = box27641_14_gram32_run0 :=
  box27641_14_gram32_run0_eq

def box27641_14_gram32 : Tree 12 := .close 24 0x7062768171a970a997a8a098a98771a56094a84140317598a19586548593849354938193719396b18691549153914391
private theorem box27641_14_gram32_checked : box27641_14_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram32_run (by decide +kernel)

def box27641_14_gram30 : Tree 12 := .split 2 0x86b9a195 1 9 (102295722660156) box27641_14_gram31 box27641_14_gram32
private theorem box27641_14_gram30_checked : box27641_14_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram30_run box27641_14_gram30_left_eq box27641_14_gram30_right_eq box27641_14_gram31_checked box27641_14_gram32_checked

private def box27641_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram29_right.bind (run row27641Orientation.signs 19 0xa094a95050a9a08770627681612086b971a56094965486915491549086b97598b89585915091))).map Grid.toRows)
private def box27641_14_gram33_run0 : Option (Grid 12) := box27641_14_gram33_run0Rows.map Grid.ofRows
private theorem box27641_14_gram33_run0_eq : (box27641_14_gram29_right.bind (run row27641Orientation.signs 19 0xa094a95050a9a08770627681612086b971a56094965486915491549086b97598b89585915091)) = box27641_14_gram33_run0 := by decide +kernel

private theorem box27641_14_gram33_run : box27641_14_gram29_right.bind (run row27641Orientation.signs 19 0xa094a95050a9a08770627681612086b971a56094965486915491549086b97598b89585915091) = box27641_14_gram33_run0 :=
  box27641_14_gram33_run0_eq

def box27641_14_gram33 : Tree 12 := .close 19 0xa094a95050a9a08770627681612086b971a56094965486915491549086b97598b89585915091
private theorem box27641_14_gram33_checked : box27641_14_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram33_run (by decide +kernel)

def box27641_14_gram29 : Tree 12 := .split 9 0x719397a88091a841403181934391a0919031 5 9 (-76354987197960) box27641_14_gram30 box27641_14_gram33
private theorem box27641_14_gram29_checked : box27641_14_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram29_run box27641_14_gram29_left_eq box27641_14_gram29_right_eq box27641_14_gram30_checked box27641_14_gram33_checked

private def box27641_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram28_right.bind (run row27641Orientation.signs 32 0x80a7a087706276818641612071bab7a970a997a8a89771a5ba956094719386919641612075a997a8a98760948091a841403186b9b195a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_14_gram34_run0 : Option (Grid 12) := box27641_14_gram34_run0Rows.map Grid.ofRows
private theorem box27641_14_gram34_run0_eq : (box27641_14_gram28_right.bind (run row27641Orientation.signs 32 0x80a7a087706276818641612071bab7a970a997a8a89771a5ba956094719386919641612075a997a8a98760948091a841403186b9b195a1958493819396b14391a0919031)) = box27641_14_gram34_run0 := by decide +kernel

private def box27641_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram34_run0.bind (run row27641Orientation.signs 2 0x80a7a087))).map Grid.toRows)
private def box27641_14_gram34_run32 : Option (Grid 12) := box27641_14_gram34_run32Rows.map Grid.ofRows
private theorem box27641_14_gram34_run32_eq : (box27641_14_gram34_run0.bind (run row27641Orientation.signs 2 0x80a7a087)) = box27641_14_gram34_run32 := by decide +kernel

private theorem box27641_14_gram34_run : box27641_14_gram28_right.bind (run row27641Orientation.signs 34 0x80a7a087706276818641612071bab7a970a997a8a89771a5ba956094719386919641612075a997a8a98760948091a841403186b9b195a1958493819396b14391a0919031) = box27641_14_gram34_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x80a7a087706276818641612071bab7a970a997a8a89771a5ba956094719386919641612075a997a8a98760948091a841403186b9b195a1958493819396b14391a0919031 box27641_14_gram34_run0_eq (box27641_14_gram34_run32_eq)

def box27641_14_gram34 : Tree 12 := .close 34 0x80a7a087706276818641612071bab7a970a997a8a89771a5ba956094719386919641612075a997a8a98760948091a841403186b9b195a1958493819396b14391a0919031
private theorem box27641_14_gram34_checked : box27641_14_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram34_run (by decide +kernel)

def box27641_14_gram28 : Tree 12 := .split 9 0x7398a89797a8a89797a8a897b895a1958593 1 9 (111339933914586) box27641_14_gram29 box27641_14_gram34
private theorem box27641_14_gram28_checked : box27641_14_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram28_run box27641_14_gram28_left_eq box27641_14_gram28_right_eq box27641_14_gram29_checked box27641_14_gram34_checked

def box27641_14_gram22 : Tree 12 := .split 8 0x7183739897a8a051a841a195819396b1 5 9 (-85870312185810) box27641_14_gram23 box27641_14_gram28
private theorem box27641_14_gram22_checked : box27641_14_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram22_run box27641_14_gram22_left_eq box27641_14_gram22_right_eq box27641_14_gram23_checked box27641_14_gram28_checked

def box27641_14_gram10 : Tree 12 := .split 0 0x0 1 9 (93251511405726) box27641_14_gram11 box27641_14_gram22
private theorem box27641_14_gram10_checked : box27641_14_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram10_run box27641_14_gram10_left_eq box27641_14_gram10_right_eq box27641_14_gram11_checked box27641_14_gram22_checked

private theorem box27641_14_gram35_run : box27641_14_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_14_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_14_gram9_right

private def box27641_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_right 0 0 1 9 (93251511405726) false).map Grid.toRows)
private def box27641_14_gram35_left : Option (Grid 12) := box27641_14_gram35_leftRows.map Grid.ofRows
private theorem box27641_14_gram35_left_eq : splitChild? row27641Orientation.signs box27641_14_gram9_right 0 0 1 9 (93251511405726) false = box27641_14_gram35_left := by decide +kernel

private def box27641_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram9_right 0 0 1 9 (93251511405726) true).map Grid.toRows)
private def box27641_14_gram35_right : Option (Grid 12) := box27641_14_gram35_rightRows.map Grid.ofRows
private theorem box27641_14_gram35_right_eq : splitChild? row27641Orientation.signs box27641_14_gram9_right 0 0 1 9 (93251511405726) true = box27641_14_gram35_right := by decide +kernel

private def box27641_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram35_left.bind (run row27641Orientation.signs 20 0x6591956165909650651061a4609496a1a69165915061a6516051a195a19460945091409196419041))).map Grid.toRows)
private def box27641_14_gram36_run0 : Option (Grid 12) := box27641_14_gram36_run0Rows.map Grid.ofRows
private theorem box27641_14_gram36_run0_eq : (box27641_14_gram35_left.bind (run row27641Orientation.signs 20 0x6591956165909650651061a4609496a1a69165915061a6516051a195a19460945091409196419041)) = box27641_14_gram36_run0 := by decide +kernel

private theorem box27641_14_gram36_run : box27641_14_gram35_left.bind (run row27641Orientation.signs 20 0x6591956165909650651061a4609496a1a69165915061a6516051a195a19460945091409196419041) = box27641_14_gram36_run0 :=
  box27641_14_gram36_run0_eq

def box27641_14_gram36 : Tree 12 := .close 20 0x6591956165909650651061a4609496a1a69165915061a6516051a195a19460945091409196419041
private theorem box27641_14_gram36_checked : box27641_14_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram36_run (by decide +kernel)

private def box27641_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram35_right.bind (run row27641Orientation.signs 8 0x5061a051a1956094819396b150919031))).map Grid.toRows)
private def box27641_14_gram37_run0 : Option (Grid 12) := box27641_14_gram37_run0Rows.map Grid.ofRows
private theorem box27641_14_gram37_run0_eq : (box27641_14_gram35_right.bind (run row27641Orientation.signs 8 0x5061a051a1956094819396b150919031)) = box27641_14_gram37_run0 := by decide +kernel

private theorem box27641_14_gram37_run : box27641_14_gram35_right.bind (run row27641Orientation.signs 8 0x5061a051a1956094819396b150919031) = box27641_14_gram37_run0 :=
  box27641_14_gram37_run0_eq

private def box27641_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram37_run0 0 0 5 9 (-47809012234410) false).map Grid.toRows)
private def box27641_14_gram37_left : Option (Grid 12) := box27641_14_gram37_leftRows.map Grid.ofRows
private theorem box27641_14_gram37_left_eq : splitChild? row27641Orientation.signs box27641_14_gram37_run0 0 0 5 9 (-47809012234410) false = box27641_14_gram37_left := by decide +kernel

private def box27641_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram37_run0 0 0 5 9 (-47809012234410) true).map Grid.toRows)
private def box27641_14_gram37_right : Option (Grid 12) := box27641_14_gram37_rightRows.map Grid.ofRows
private theorem box27641_14_gram37_right_eq : splitChild? row27641Orientation.signs box27641_14_gram37_run0 0 0 5 9 (-47809012234410) true = box27641_14_gram37_right := by decide +kernel

private def box27641_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram37_left.bind (run row27641Orientation.signs 8 0x7398a89797a8a05186b9b895a1958593))).map Grid.toRows)
private def box27641_14_gram38_run0 : Option (Grid 12) := box27641_14_gram38_run0Rows.map Grid.ofRows
private theorem box27641_14_gram38_run0_eq : (box27641_14_gram37_left.bind (run row27641Orientation.signs 8 0x7398a89797a8a05186b9b895a1958593)) = box27641_14_gram38_run0 := by decide +kernel

private theorem box27641_14_gram38_run : box27641_14_gram37_left.bind (run row27641Orientation.signs 8 0x7398a89797a8a05186b9b895a1958593) = box27641_14_gram38_run0 :=
  box27641_14_gram38_run0_eq

private def box27641_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram38_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27641_14_gram38_left : Option (Grid 12) := box27641_14_gram38_leftRows.map Grid.ofRows
private theorem box27641_14_gram38_left_eq : splitChild? row27641Orientation.signs box27641_14_gram38_run0 0 0 1 9 (111339933914586) false = box27641_14_gram38_left := by decide +kernel

private def box27641_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram38_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27641_14_gram38_right : Option (Grid 12) := box27641_14_gram38_rightRows.map Grid.ofRows
private theorem box27641_14_gram38_right_eq : splitChild? row27641Orientation.signs box27641_14_gram38_run0 0 0 1 9 (111339933914586) true = box27641_14_gram38_right := by decide +kernel

private def box27641_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram38_left.bind (run row27641Orientation.signs 24 0xa087a09570627681612071a56094965486547183869154918091a84140317598a1958593549381935391439150919031))).map Grid.toRows)
private def box27641_14_gram39_run0 : Option (Grid 12) := box27641_14_gram39_run0Rows.map Grid.ofRows
private theorem box27641_14_gram39_run0_eq : (box27641_14_gram38_left.bind (run row27641Orientation.signs 24 0xa087a09570627681612071a56094965486547183869154918091a84140317598a1958593549381935391439150919031)) = box27641_14_gram39_run0 := by decide +kernel

private theorem box27641_14_gram39_run : box27641_14_gram38_left.bind (run row27641Orientation.signs 24 0xa087a09570627681612071a56094965486547183869154918091a84140317598a1958593549381935391439150919031) = box27641_14_gram39_run0 :=
  box27641_14_gram39_run0_eq

def box27641_14_gram39 : Tree 12 := .close 24 0xa087a09570627681612071a56094965486547183869154918091a84140317598a1958593549381935391439150919031
private theorem box27641_14_gram39_checked : box27641_14_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram39_run (by decide +kernel)

private def box27641_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram38_right.bind (run row27641Orientation.signs 32 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691b26182615061a6519641864192316021216092306120321060948691964160212160612097a8a9876094a841a3414031b195a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_14_gram40_run0 : Option (Grid 12) := box27641_14_gram40_run0Rows.map Grid.ofRows
private theorem box27641_14_gram40_run0_eq : (box27641_14_gram38_right.bind (run row27641Orientation.signs 32 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691b26182615061a6519641864192316021216092306120321060948691964160212160612097a8a9876094a841a3414031b195a1958493819396b14391a0919031)) = box27641_14_gram40_run0 := by decide +kernel

private def box27641_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram40_run0.bind (run row27641Orientation.signs 28 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691))).map Grid.toRows)
private def box27641_14_gram40_run32 : Option (Grid 12) := box27641_14_gram40_run32Rows.map Grid.ofRows
private theorem box27641_14_gram40_run32_eq : (box27641_14_gram40_run0.bind (run row27641Orientation.signs 28 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691)) = box27641_14_gram40_run32 := by decide +kernel

private theorem box27641_14_gram40_run : box27641_14_gram38_right.bind (run row27641Orientation.signs 60 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691b26182615061a6519641864192316021216092306120321060948691964160212160612097a8a9876094a841a3414031b195a1958493819396b14391a0919031) = box27641_14_gram40_run32 :=
  run_from_eq row27641Orientation.signs 32 28 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691b26182615061a6519641864192316021216092306120321060948691964160212160612097a8a9876094a841a3414031b195a1958493819396b14391a0919031 box27641_14_gram40_run0_eq (box27641_14_gram40_run32_eq)

def box27641_14_gram40 : Tree 12 := .close 60 0x321032a921a9a398a287a19592618261a84192a0a1902160a940a28792a3a062a681826192316021a29021603210a897a28792b6a0958691b26182615061a6519641864192316021216092306120321060948691964160212160612097a8a9876094a841a3414031b195a1958493819396b14391a0919031
private theorem box27641_14_gram40_checked : box27641_14_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram40_run (by decide +kernel)

def box27641_14_gram38 : Tree 12 := .split 8 0x7398a89797a8a05186b9b895a1958593 1 9 (111339933914586) box27641_14_gram39 box27641_14_gram40
private theorem box27641_14_gram38_checked : box27641_14_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram38_run box27641_14_gram38_left_eq box27641_14_gram38_right_eq box27641_14_gram39_checked box27641_14_gram40_checked

private def box27641_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram37_right.bind (run row27641Orientation.signs 11 0x7598739897a8a897a841549086b9b895a19585935091))).map Grid.toRows)
private def box27641_14_gram41_run0 : Option (Grid 12) := box27641_14_gram41_run0Rows.map Grid.ofRows
private theorem box27641_14_gram41_run0_eq : (box27641_14_gram37_right.bind (run row27641Orientation.signs 11 0x7598739897a8a897a841549086b9b895a19585935091)) = box27641_14_gram41_run0 := by decide +kernel

private theorem box27641_14_gram41_run : box27641_14_gram37_right.bind (run row27641Orientation.signs 11 0x7598739897a8a897a841549086b9b895a19585935091) = box27641_14_gram41_run0 :=
  box27641_14_gram41_run0_eq

private def box27641_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram41_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27641_14_gram41_left : Option (Grid 12) := box27641_14_gram41_leftRows.map Grid.ofRows
private theorem box27641_14_gram41_left_eq : splitChild? row27641Orientation.signs box27641_14_gram41_run0 0 0 1 9 (111339933914586) false = box27641_14_gram41_left := by decide +kernel

private def box27641_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram41_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27641_14_gram41_right : Option (Grid 12) := box27641_14_gram41_rightRows.map Grid.ofRows
private theorem box27641_14_gram41_right_eq : splitChild? row27641Orientation.signs box27641_14_gram41_run0 0 0 1 9 (111339933914586) true = box27641_14_gram41_right := by decide +kernel

private def box27641_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram41_left.bind (run row27641Orientation.signs 6 0x619565a461949654a6915491))).map Grid.toRows)
private def box27641_14_gram42_run0 : Option (Grid 12) := box27641_14_gram42_run0Rows.map Grid.ofRows
private theorem box27641_14_gram42_run0_eq : (box27641_14_gram41_left.bind (run row27641Orientation.signs 6 0x619565a461949654a6915491)) = box27641_14_gram42_run0 := by decide +kernel

private theorem box27641_14_gram42_run : box27641_14_gram41_left.bind (run row27641Orientation.signs 6 0x619565a461949654a6915491) = box27641_14_gram42_run0 :=
  box27641_14_gram42_run0_eq

def box27641_14_gram42 : Tree 12 := .close 6 0x619565a461949654a6915491
private theorem box27641_14_gram42_checked : box27641_14_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram42_run (by decide +kernel)

private def box27641_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram41_right.bind (run row27641Orientation.signs 26 0xa087a095a96470628091a68176815061a651a84186b9a89771a5a195619460949654849381937193718386915491439140919031))).map Grid.toRows)
private def box27641_14_gram43_run0 : Option (Grid 12) := box27641_14_gram43_run0Rows.map Grid.ofRows
private theorem box27641_14_gram43_run0_eq : (box27641_14_gram41_right.bind (run row27641Orientation.signs 26 0xa087a095a96470628091a68176815061a651a84186b9a89771a5a195619460949654849381937193718386915491439140919031)) = box27641_14_gram43_run0 := by decide +kernel

private theorem box27641_14_gram43_run : box27641_14_gram41_right.bind (run row27641Orientation.signs 26 0xa087a095a96470628091a68176815061a651a84186b9a89771a5a195619460949654849381937193718386915491439140919031) = box27641_14_gram43_run0 :=
  box27641_14_gram43_run0_eq

def box27641_14_gram43 : Tree 12 := .close 26 0xa087a095a96470628091a68176815061a651a84186b9a89771a5a195619460949654849381937193718386915491439140919031
private theorem box27641_14_gram43_checked : box27641_14_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram43_run (by decide +kernel)

def box27641_14_gram41 : Tree 12 := .split 11 0x7598739897a8a897a841549086b9b895a19585935091 1 9 (111339933914586) box27641_14_gram42 box27641_14_gram43
private theorem box27641_14_gram41_checked : box27641_14_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram41_run box27641_14_gram41_left_eq box27641_14_gram41_right_eq box27641_14_gram42_checked box27641_14_gram43_checked

def box27641_14_gram37 : Tree 12 := .split 8 0x5061a051a1956094819396b150919031 5 9 (-47809012234410) box27641_14_gram38 box27641_14_gram41
private theorem box27641_14_gram37_checked : box27641_14_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram37_run box27641_14_gram37_left_eq box27641_14_gram37_right_eq box27641_14_gram38_checked box27641_14_gram41_checked

def box27641_14_gram35 : Tree 12 := .split 0 0x0 1 9 (93251511405726) box27641_14_gram36 box27641_14_gram37
private theorem box27641_14_gram35_checked : box27641_14_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram35_run box27641_14_gram35_left_eq box27641_14_gram35_right_eq box27641_14_gram36_checked box27641_14_gram37_checked

def box27641_14_gram9 : Tree 12 := .split 1 0x8531 5 9 (-66839662210110) box27641_14_gram10 box27641_14_gram35
theorem box27641_14_gram9_checked : box27641_14_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram9_run box27641_14_gram9_left_eq box27641_14_gram9_right_eq box27641_14_gram10_checked box27641_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
