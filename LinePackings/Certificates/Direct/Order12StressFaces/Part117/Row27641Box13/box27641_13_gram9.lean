module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box13.Bounds

/-! # Gram checks for row 27641 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194))).map Grid.toRows)
private def box27641_13_gram9_run0 : Option (Grid 12) := box27641_13_gram9_run0Rows.map Grid.ofRows
private theorem box27641_13_gram9_run0_eq : (box27641_13_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194)) = box27641_13_gram9_run0 := by decide +kernel

private theorem box27641_13_gram9_run : box27641_13_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194) = box27641_13_gram9_run0 :=
  box27641_13_gram9_run0_eq

private def box27641_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram9_run0 0 0 5 9 (-66263431973854) false).map Grid.toRows)
private def box27641_13_gram9_left : Option (Grid 12) := box27641_13_gram9_leftRows.map Grid.ofRows
private theorem box27641_13_gram9_left_eq : splitChild? row27641Orientation.signs box27641_13_gram9_run0 0 0 5 9 (-66263431973854) false = box27641_13_gram9_left := by decide +kernel

private def box27641_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram9_run0 0 0 5 9 (-66263431973854) true).map Grid.toRows)
private def box27641_13_gram9_right : Option (Grid 12) := box27641_13_gram9_rightRows.map Grid.ofRows
private theorem box27641_13_gram9_right_eq : splitChild? row27641Orientation.signs box27641_13_gram9_run0 0 0 5 9 (-66263431973854) true = box27641_13_gram9_right := by decide +kernel

private def box27641_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram9_left.bind (run row27641Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box27641_13_gram10_run0 : Option (Grid 12) := box27641_13_gram10_run0Rows.map Grid.ofRows
private theorem box27641_13_gram10_run0_eq : (box27641_13_gram9_left.bind (run row27641Orientation.signs 1 0x85a9)) = box27641_13_gram10_run0 := by decide +kernel

private theorem box27641_13_gram10_run : box27641_13_gram9_left.bind (run row27641Orientation.signs 1 0x85a9) = box27641_13_gram10_run0 :=
  box27641_13_gram10_run0_eq

private def box27641_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram10_run0 0 0 1 9 (92805343770032) false).map Grid.toRows)
private def box27641_13_gram10_left : Option (Grid 12) := box27641_13_gram10_leftRows.map Grid.ofRows
private theorem box27641_13_gram10_left_eq : splitChild? row27641Orientation.signs box27641_13_gram10_run0 0 0 1 9 (92805343770032) false = box27641_13_gram10_left := by decide +kernel

private def box27641_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram10_run0 0 0 1 9 (92805343770032) true).map Grid.toRows)
private def box27641_13_gram10_right : Option (Grid 12) := box27641_13_gram10_rightRows.map Grid.ofRows
private theorem box27641_13_gram10_right_eq : splitChild? row27641Orientation.signs box27641_13_gram10_run0 0 0 1 9 (92805343770032) true = box27641_13_gram10_right := by decide +kernel

private def box27641_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram10_left.bind (run row27641Orientation.signs 12 0x86b9b8a9a051a84165b96394a19491848493819343919641))).map Grid.toRows)
private def box27641_13_gram11_run0 : Option (Grid 12) := box27641_13_gram11_run0Rows.map Grid.ofRows
private theorem box27641_13_gram11_run0_eq : (box27641_13_gram10_left.bind (run row27641Orientation.signs 12 0x86b9b8a9a051a84165b96394a19491848493819343919641)) = box27641_13_gram11_run0 := by decide +kernel

private theorem box27641_13_gram11_run : box27641_13_gram10_left.bind (run row27641Orientation.signs 12 0x86b9b8a9a051a84165b96394a19491848493819343919641) = box27641_13_gram11_run0 :=
  box27641_13_gram11_run0_eq

private def box27641_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram11_run0 0 0 5 9 (-85554001909617) false).map Grid.toRows)
private def box27641_13_gram11_left : Option (Grid 12) := box27641_13_gram11_leftRows.map Grid.ofRows
private theorem box27641_13_gram11_left_eq : splitChild? row27641Orientation.signs box27641_13_gram11_run0 0 0 5 9 (-85554001909617) false = box27641_13_gram11_left := by decide +kernel

private def box27641_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram11_run0 0 0 5 9 (-85554001909617) true).map Grid.toRows)
private def box27641_13_gram11_right : Option (Grid 12) := box27641_13_gram11_rightRows.map Grid.ofRows
private theorem box27641_13_gram11_right_eq : splitChild? row27641Orientation.signs box27641_13_gram11_run0 0 0 5 9 (-85554001909617) true = box27641_13_gram11_right := by decide +kernel

private def box27641_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram11_left.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_13_gram12_run0 : Option (Grid 12) := box27641_13_gram12_run0Rows.map Grid.ofRows
private theorem box27641_13_gram12_run0_eq : (box27641_13_gram11_left.bind (run row27641Orientation.signs 1 0x8593)) = box27641_13_gram12_run0 := by decide +kernel

private theorem box27641_13_gram12_run : box27641_13_gram11_left.bind (run row27641Orientation.signs 1 0x8593) = box27641_13_gram12_run0 :=
  box27641_13_gram12_run0_eq

private def box27641_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram12_run0 0 0 1 9 (75327881441304) false).map Grid.toRows)
private def box27641_13_gram12_left : Option (Grid 12) := box27641_13_gram12_leftRows.map Grid.ofRows
private theorem box27641_13_gram12_left_eq : splitChild? row27641Orientation.signs box27641_13_gram12_run0 0 0 1 9 (75327881441304) false = box27641_13_gram12_left := by decide +kernel

private def box27641_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram12_run0 0 0 1 9 (75327881441304) true).map Grid.toRows)
private def box27641_13_gram12_right : Option (Grid 12) := box27641_13_gram12_rightRows.map Grid.ofRows
private theorem box27641_13_gram12_right_eq : splitChild? row27641Orientation.signs box27641_13_gram12_run0 0 0 1 9 (75327881441304) true = box27641_13_gram12_right := by decide +kernel

private def box27641_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram12_left.bind (run row27641Orientation.signs 32 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184a96486548493a653a69186918591549153914391b26182616051a8418641a34121606120541086946394a1948194609491848493869143915091409196419041))).map Grid.toRows)
private def box27641_13_gram13_run0 : Option (Grid 12) := box27641_13_gram13_run0Rows.map Grid.ofRows
private theorem box27641_13_gram13_run0_eq : (box27641_13_gram12_left.bind (run row27641Orientation.signs 32 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184a96486548493a653a69186918591549153914391b26182616051a8418641a34121606120541086946394a1948194609491848493869143915091409196419041)) = box27641_13_gram13_run0 := by decide +kernel

private def box27641_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram13_run0.bind (run row27641Orientation.signs 24 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184))).map Grid.toRows)
private def box27641_13_gram13_run32 : Option (Grid 12) := box27641_13_gram13_run32Rows.map Grid.ofRows
private theorem box27641_13_gram13_run32_eq : (box27641_13_gram13_run0.bind (run row27641Orientation.signs 24 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184)) = box27641_13_gram13_run32 := by decide +kernel

private theorem box27641_13_gram13_run : box27641_13_gram12_left.bind (run row27641Orientation.signs 56 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184a96486548493a653a69186918591549153914391b26182616051a8418641a34121606120541086946394a1948194609491848493869143915091409196419041) = box27641_13_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 24 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184a96486548493a653a69186918591549153914391b26182616051a8418641a34121606120541086946394a1948194609491848493869143915091409196419041 box27641_13_gram13_run0_eq (box27641_13_gram13_run32_eq)

def box27641_13_gram13 : Tree 12 := .close 56 0x20a9a287a964a054a653a092a6915491a291a09192618261a8412160923061203210a28792b66394a194609496849184a96486548493a653a69186918591549153914391b26182616051a8418641a34121606120541086946394a1948194609491848493869143915091409196419041
private theorem box27641_13_gram13_checked : box27641_13_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram13_run (by decide +kernel)

private def box27641_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a89750a997a88491a0918091a8414031a19581939031))).map Grid.toRows)
private def box27641_13_gram14_run0 : Option (Grid 12) := box27641_13_gram14_run0Rows.map Grid.ofRows
private theorem box27641_13_gram14_run0_eq : (box27641_13_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a89750a997a88491a0918091a8414031a19581939031)) = box27641_13_gram14_run0 := by decide +kernel

private theorem box27641_13_gram14_run : box27641_13_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a89750a997a88491a0918091a8414031a19581939031) = box27641_13_gram14_run0 :=
  box27641_13_gram14_run0_eq

private def box27641_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram14_run0 0 0 5 9 (-95199286877499) false).map Grid.toRows)
private def box27641_13_gram14_left : Option (Grid 12) := box27641_13_gram14_leftRows.map Grid.ofRows
private theorem box27641_13_gram14_left_eq : splitChild? row27641Orientation.signs box27641_13_gram14_run0 0 0 5 9 (-95199286877499) false = box27641_13_gram14_left := by decide +kernel

private def box27641_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram14_run0 0 0 5 9 (-95199286877499) true).map Grid.toRows)
private def box27641_13_gram14_right : Option (Grid 12) := box27641_13_gram14_rightRows.map Grid.ofRows
private theorem box27641_13_gram14_right_eq : splitChild? row27641Orientation.signs box27641_13_gram14_run0 0 0 5 9 (-95199286877499) true = box27641_13_gram14_right := by decide +kernel

private def box27641_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram14_left.bind (run row27641Orientation.signs 10 0x71937183739897a871a5a84175a950a9a9b5a195))).map Grid.toRows)
private def box27641_13_gram15_run0 : Option (Grid 12) := box27641_13_gram15_run0Rows.map Grid.ofRows
private theorem box27641_13_gram15_run0_eq : (box27641_13_gram14_left.bind (run row27641Orientation.signs 10 0x71937183739897a871a5a84175a950a9a9b5a195)) = box27641_13_gram15_run0 := by decide +kernel

private theorem box27641_13_gram15_run : box27641_13_gram14_left.bind (run row27641Orientation.signs 10 0x71937183739897a871a5a84175a950a9a9b5a195) = box27641_13_gram15_run0 :=
  box27641_13_gram15_run0_eq

private def box27641_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram15_run0 0 0 1 9 (84066612605668) false).map Grid.toRows)
private def box27641_13_gram15_left : Option (Grid 12) := box27641_13_gram15_leftRows.map Grid.ofRows
private theorem box27641_13_gram15_left_eq : splitChild? row27641Orientation.signs box27641_13_gram15_run0 0 0 1 9 (84066612605668) false = box27641_13_gram15_left := by decide +kernel

private def box27641_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram15_run0 0 0 1 9 (84066612605668) true).map Grid.toRows)
private def box27641_13_gram15_right : Option (Grid 12) := box27641_13_gram15_rightRows.map Grid.ofRows
private theorem box27641_13_gram15_right_eq : splitChild? row27641Orientation.signs box27641_13_gram15_run0 0 0 1 9 (84066612605668) true = box27641_13_gram15_right := by decide +kernel

private def box27641_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram15_left.bind (run row27641Orientation.signs 32 0x706276818671719097807620612070a8a08771a56094965470628691549180917681a8414031612075a87598609496548654859354938193869185918491549153914391a09196419031))).map Grid.toRows)
private def box27641_13_gram16_run0 : Option (Grid 12) := box27641_13_gram16_run0Rows.map Grid.ofRows
private theorem box27641_13_gram16_run0_eq : (box27641_13_gram15_left.bind (run row27641Orientation.signs 32 0x706276818671719097807620612070a8a08771a56094965470628691549180917681a8414031612075a87598609496548654859354938193869185918491549153914391a09196419031)) = box27641_13_gram16_run0 := by decide +kernel

private def box27641_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram16_run0.bind (run row27641Orientation.signs 5 0x70627681867171909780))).map Grid.toRows)
private def box27641_13_gram16_run32 : Option (Grid 12) := box27641_13_gram16_run32Rows.map Grid.ofRows
private theorem box27641_13_gram16_run32_eq : (box27641_13_gram16_run0.bind (run row27641Orientation.signs 5 0x70627681867171909780)) = box27641_13_gram16_run32 := by decide +kernel

private theorem box27641_13_gram16_run : box27641_13_gram15_left.bind (run row27641Orientation.signs 37 0x706276818671719097807620612070a8a08771a56094965470628691549180917681a8414031612075a87598609496548654859354938193869185918491549153914391a09196419031) = box27641_13_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0x706276818671719097807620612070a8a08771a56094965470628691549180917681a8414031612075a87598609496548654859354938193869185918491549153914391a09196419031 box27641_13_gram16_run0_eq (box27641_13_gram16_run32_eq)

def box27641_13_gram16 : Tree 12 := .close 37 0x706276818671719097807620612070a8a08771a56094965470628691549180917681a8414031612075a87598609496548654859354938193869185918491549153914391a09196419031
private theorem box27641_13_gram16_checked : box27641_13_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram16_run (by decide +kernel)

private def box27641_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram15_right.bind (run row27641Orientation.signs 32 0x90646072768196418641612071a997a870a8a897a9876094965471938691a09180919781a8414031549070a9a195819371938491549143915091409196419031))).map Grid.toRows)
private def box27641_13_gram17_run0 : Option (Grid 12) := box27641_13_gram17_run0Rows.map Grid.ofRows
private theorem box27641_13_gram17_run0_eq : (box27641_13_gram15_right.bind (run row27641Orientation.signs 32 0x90646072768196418641612071a997a870a8a897a9876094965471938691a09180919781a8414031549070a9a195819371938491549143915091409196419031)) = box27641_13_gram17_run0 := by decide +kernel

private theorem box27641_13_gram17_run : box27641_13_gram15_right.bind (run row27641Orientation.signs 32 0x90646072768196418641612071a997a870a8a897a9876094965471938691a09180919781a8414031549070a9a195819371938491549143915091409196419031) = box27641_13_gram17_run0 :=
  box27641_13_gram17_run0_eq

def box27641_13_gram17 : Tree 12 := .close 32 0x90646072768196418641612071a997a870a8a897a9876094965471938691a09180919781a8414031549070a9a195819371938491549143915091409196419031
private theorem box27641_13_gram17_checked : box27641_13_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram17_run (by decide +kernel)

def box27641_13_gram15 : Tree 12 := .split 10 0x71937183739897a871a5a84175a950a9a9b5a195 1 9 (84066612605668) box27641_13_gram16 box27641_13_gram17
private theorem box27641_13_gram15_checked : box27641_13_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram15_run box27641_13_gram15_left_eq box27641_13_gram15_right_eq box27641_13_gram16_checked box27641_13_gram17_checked

private def box27641_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram14_right.bind (run row27641Orientation.signs 32 0x7062768186717190762071a970a997a8a8977062869197817681a841a1907190a940a08770627681612071a560949654865486915491549075a875988593859153915091))).map Grid.toRows)
private def box27641_13_gram18_run0 : Option (Grid 12) := box27641_13_gram18_run0Rows.map Grid.ofRows
private theorem box27641_13_gram18_run0_eq : (box27641_13_gram14_right.bind (run row27641Orientation.signs 32 0x7062768186717190762071a970a997a8a8977062869197817681a841a1907190a940a08770627681612071a560949654865486915491549075a875988593859153915091)) = box27641_13_gram18_run0 := by decide +kernel

private def box27641_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram18_run0.bind (run row27641Orientation.signs 2 0x70627681))).map Grid.toRows)
private def box27641_13_gram18_run32 : Option (Grid 12) := box27641_13_gram18_run32Rows.map Grid.ofRows
private theorem box27641_13_gram18_run32_eq : (box27641_13_gram18_run0.bind (run row27641Orientation.signs 2 0x70627681)) = box27641_13_gram18_run32 := by decide +kernel

private theorem box27641_13_gram18_run : box27641_13_gram14_right.bind (run row27641Orientation.signs 34 0x7062768186717190762071a970a997a8a8977062869197817681a841a1907190a940a08770627681612071a560949654865486915491549075a875988593859153915091) = box27641_13_gram18_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x7062768186717190762071a970a997a8a8977062869197817681a841a1907190a940a08770627681612071a560949654865486915491549075a875988593859153915091 box27641_13_gram18_run0_eq (box27641_13_gram18_run32_eq)

def box27641_13_gram18 : Tree 12 := .close 34 0x7062768186717190762071a970a997a8a8977062869197817681a841a1907190a940a08770627681612071a560949654865486915491549075a875988593859153915091
private theorem box27641_13_gram18_checked : box27641_13_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram18_run (by decide +kernel)

def box27641_13_gram14 : Tree 12 := .split 15 0x71837398a89797a8a89750a997a88491a0918091a8414031a19581939031 5 9 (-95199286877499) box27641_13_gram15 box27641_13_gram18
private theorem box27641_13_gram14_checked : box27641_13_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram14_run box27641_13_gram14_left_eq box27641_13_gram14_right_eq box27641_13_gram15_checked box27641_13_gram18_checked

def box27641_13_gram12 : Tree 12 := .split 1 0x8593 1 9 (75327881441304) box27641_13_gram13 box27641_13_gram14
private theorem box27641_13_gram12_checked : box27641_13_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram12_run box27641_13_gram12_left_eq box27641_13_gram12_right_eq box27641_13_gram13_checked box27641_13_gram14_checked

private def box27641_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram11_right.bind (run row27641Orientation.signs 6 0x739897a8a89797a8a341a195))).map Grid.toRows)
private def box27641_13_gram19_run0 : Option (Grid 12) := box27641_13_gram19_run0Rows.map Grid.ofRows
private theorem box27641_13_gram19_run0_eq : (box27641_13_gram11_right.bind (run row27641Orientation.signs 6 0x739897a8a89797a8a341a195)) = box27641_13_gram19_run0 := by decide +kernel

private theorem box27641_13_gram19_run : box27641_13_gram11_right.bind (run row27641Orientation.signs 6 0x739897a8a89797a8a341a195) = box27641_13_gram19_run0 :=
  box27641_13_gram19_run0_eq

private def box27641_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram19_run0 0 0 1 9 (75327881441304) false).map Grid.toRows)
private def box27641_13_gram19_left : Option (Grid 12) := box27641_13_gram19_leftRows.map Grid.ofRows
private theorem box27641_13_gram19_left_eq : splitChild? row27641Orientation.signs box27641_13_gram19_run0 0 0 1 9 (75327881441304) false = box27641_13_gram19_left := by decide +kernel

private def box27641_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram19_run0 0 0 1 9 (75327881441304) true).map Grid.toRows)
private def box27641_13_gram19_right : Option (Grid 12) := box27641_13_gram19_rightRows.map Grid.ofRows
private theorem box27641_13_gram19_right_eq : splitChild? row27641Orientation.signs box27641_13_gram19_run0 0 0 1 9 (75327881441304) true = box27641_13_gram19_right := by decide +kernel

private def box27641_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram19_left.bind (run row27641Orientation.signs 15 0x10b5b195b095b16561a465b3b093a653a691659163915391509196419041))).map Grid.toRows)
private def box27641_13_gram20_run0 : Option (Grid 12) := box27641_13_gram20_run0Rows.map Grid.ofRows
private theorem box27641_13_gram20_run0_eq : (box27641_13_gram19_left.bind (run row27641Orientation.signs 15 0x10b5b195b095b16561a465b3b093a653a691659163915391509196419041)) = box27641_13_gram20_run0 := by decide +kernel

private theorem box27641_13_gram20_run : box27641_13_gram19_left.bind (run row27641Orientation.signs 15 0x10b5b195b095b16561a465b3b093a653a691659163915391509196419041) = box27641_13_gram20_run0 :=
  box27641_13_gram20_run0_eq

def box27641_13_gram20 : Tree 12 := .close 15 0x10b5b195b095b16561a465b3b093a653a691659163915391509196419041
private theorem box27641_13_gram20_checked : box27641_13_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram20_run (by decide +kernel)

private def box27641_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram19_right.bind (run row27641Orientation.signs 32 0xa950a94050a9a087a0957095a9647062a69197817681a6516120759871a5609496548654718386918591849154918091a84140315490759861a485938193a69153914391a09150919031))).map Grid.toRows)
private def box27641_13_gram21_run0 : Option (Grid 12) := box27641_13_gram21_run0Rows.map Grid.ofRows
private theorem box27641_13_gram21_run0_eq : (box27641_13_gram19_right.bind (run row27641Orientation.signs 32 0xa950a94050a9a087a0957095a9647062a69197817681a6516120759871a5609496548654718386918591849154918091a84140315490759861a485938193a69153914391a09150919031)) = box27641_13_gram21_run0 := by decide +kernel

private def box27641_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram21_run0.bind (run row27641Orientation.signs 5 0xa950a94050a9a087a095))).map Grid.toRows)
private def box27641_13_gram21_run32 : Option (Grid 12) := box27641_13_gram21_run32Rows.map Grid.ofRows
private theorem box27641_13_gram21_run32_eq : (box27641_13_gram21_run0.bind (run row27641Orientation.signs 5 0xa950a94050a9a087a095)) = box27641_13_gram21_run32 := by decide +kernel

private theorem box27641_13_gram21_run : box27641_13_gram19_right.bind (run row27641Orientation.signs 37 0xa950a94050a9a087a0957095a9647062a69197817681a6516120759871a5609496548654718386918591849154918091a84140315490759861a485938193a69153914391a09150919031) = box27641_13_gram21_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0xa950a94050a9a087a0957095a9647062a69197817681a6516120759871a5609496548654718386918591849154918091a84140315490759861a485938193a69153914391a09150919031 box27641_13_gram21_run0_eq (box27641_13_gram21_run32_eq)

def box27641_13_gram21 : Tree 12 := .close 37 0xa950a94050a9a087a0957095a9647062a69197817681a6516120759871a5609496548654718386918591849154918091a84140315490759861a485938193a69153914391a09150919031
private theorem box27641_13_gram21_checked : box27641_13_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram21_run (by decide +kernel)

def box27641_13_gram19 : Tree 12 := .split 6 0x739897a8a89797a8a341a195 1 9 (75327881441304) box27641_13_gram20 box27641_13_gram21
private theorem box27641_13_gram19_checked : box27641_13_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram19_run box27641_13_gram19_left_eq box27641_13_gram19_right_eq box27641_13_gram20_checked box27641_13_gram21_checked

def box27641_13_gram11 : Tree 12 := .split 12 0x86b9b8a9a051a84165b96394a19491848493819343919641 5 9 (-85554001909617) box27641_13_gram12 box27641_13_gram19
private theorem box27641_13_gram11_checked : box27641_13_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram11_run box27641_13_gram11_left_eq box27641_13_gram11_right_eq box27641_13_gram12_checked box27641_13_gram19_checked

private def box27641_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091))).map Grid.toRows)
private def box27641_13_gram22_run0 : Option (Grid 12) := box27641_13_gram22_run0Rows.map Grid.ofRows
private theorem box27641_13_gram22_run0_eq : (box27641_13_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091)) = box27641_13_gram22_run0 := by decide +kernel

private theorem box27641_13_gram22_run : box27641_13_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091) = box27641_13_gram22_run0 :=
  box27641_13_gram22_run0_eq

private def box27641_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram22_run0 0 0 5 9 (-85554001909617) false).map Grid.toRows)
private def box27641_13_gram22_left : Option (Grid 12) := box27641_13_gram22_leftRows.map Grid.ofRows
private theorem box27641_13_gram22_left_eq : splitChild? row27641Orientation.signs box27641_13_gram22_run0 0 0 5 9 (-85554001909617) false = box27641_13_gram22_left := by decide +kernel

private def box27641_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram22_run0 0 0 5 9 (-85554001909617) true).map Grid.toRows)
private def box27641_13_gram22_right : Option (Grid 12) := box27641_13_gram22_rightRows.map Grid.ofRows
private theorem box27641_13_gram22_right_eq : splitChild? row27641Orientation.signs box27641_13_gram22_run0 0 0 5 9 (-85554001909617) true = box27641_13_gram22_right := by decide +kernel

private def box27641_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram22_left.bind (run row27641Orientation.signs 8 0x86b9b8a971a5a84175a9b895a1958593))).map Grid.toRows)
private def box27641_13_gram23_run0 : Option (Grid 12) := box27641_13_gram23_run0Rows.map Grid.ofRows
private theorem box27641_13_gram23_run0_eq : (box27641_13_gram22_left.bind (run row27641Orientation.signs 8 0x86b9b8a971a5a84175a9b895a1958593)) = box27641_13_gram23_run0 := by decide +kernel

private theorem box27641_13_gram23_run : box27641_13_gram22_left.bind (run row27641Orientation.signs 8 0x86b9b8a971a5a84175a9b895a1958593) = box27641_13_gram23_run0 :=
  box27641_13_gram23_run0_eq

private def box27641_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram23_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27641_13_gram23_left : Option (Grid 12) := box27641_13_gram23_leftRows.map Grid.ofRows
private theorem box27641_13_gram23_left_eq : splitChild? row27641Orientation.signs box27641_13_gram23_run0 0 0 1 9 (111127465677088) false = box27641_13_gram23_left := by decide +kernel

private def box27641_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram23_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27641_13_gram23_right : Option (Grid 12) := box27641_13_gram23_rightRows.map Grid.ofRows
private theorem box27641_13_gram23_right_eq : splitChild? row27641Orientation.signs box27641_13_gram23_run0 0 0 1 9 (111127465677088) true = box27641_13_gram23_right := by decide +kernel

private def box27641_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram23_left.bind (run row27641Orientation.signs 17 0x719397a87398a89797a8a89797a8a98760948691a841403181934391a09180919031))).map Grid.toRows)
private def box27641_13_gram24_run0 : Option (Grid 12) := box27641_13_gram24_run0Rows.map Grid.ofRows
private theorem box27641_13_gram24_run0_eq : (box27641_13_gram23_left.bind (run row27641Orientation.signs 17 0x719397a87398a89797a8a89797a8a98760948691a841403181934391a09180919031)) = box27641_13_gram24_run0 := by decide +kernel

private theorem box27641_13_gram24_run : box27641_13_gram23_left.bind (run row27641Orientation.signs 17 0x719397a87398a89797a8a89797a8a98760948691a841403181934391a09180919031) = box27641_13_gram24_run0 :=
  box27641_13_gram24_run0_eq

private def box27641_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram24_run0 0 0 5 9 (-95199286877499) false).map Grid.toRows)
private def box27641_13_gram24_left : Option (Grid 12) := box27641_13_gram24_leftRows.map Grid.ofRows
private theorem box27641_13_gram24_left_eq : splitChild? row27641Orientation.signs box27641_13_gram24_run0 0 0 5 9 (-95199286877499) false = box27641_13_gram24_left := by decide +kernel

private def box27641_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram24_run0 0 0 5 9 (-95199286877499) true).map Grid.toRows)
private def box27641_13_gram24_right : Option (Grid 12) := box27641_13_gram24_rightRows.map Grid.ofRows
private theorem box27641_13_gram24_right_eq : splitChild? row27641Orientation.signs box27641_13_gram24_run0 0 0 5 9 (-95199286877499) true = box27641_13_gram24_right := by decide +kernel

private def box27641_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186707130762070a971a8a89760946072706296b186b197817681a940b8a9b1a971a970a997a8ba9586b1a051a841a940b195a195a0955091))).map Grid.toRows)
private def box27641_13_gram25_run0 : Option (Grid 12) := box27641_13_gram25_run0Rows.map Grid.ofRows
private theorem box27641_13_gram25_run0_eq : (box27641_13_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186707130762070a971a8a89760946072706296b186b197817681a940b8a9b1a971a970a997a8ba9586b1a051a841a940b195a195a0955091)) = box27641_13_gram25_run0 := by decide +kernel

private theorem box27641_13_gram25_run : box27641_13_gram24_left.bind (run row27641Orientation.signs 30 0x7062768186707130762070a971a8a89760946072706296b186b197817681a940b8a9b1a971a970a997a8ba9586b1a051a841a940b195a195a0955091) = box27641_13_gram25_run0 :=
  box27641_13_gram25_run0_eq

def box27641_13_gram25 : Tree 12 := .close 30 0x7062768186707130762070a971a8a89760946072706296b186b197817681a940b8a9b1a971a970a997a8ba9586b1a051a841a940b195a195a0955091
private theorem box27641_13_gram25_checked : box27641_13_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram25_run (by decide +kernel)

private def box27641_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram24_right.bind (run row27641Orientation.signs 32 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a940762071a970a97398a0876072706297817681762171a970a97193978171a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195))).map Grid.toRows)
private def box27641_13_gram26_run0 : Option (Grid 12) := box27641_13_gram26_run0Rows.map Grid.ofRows
private theorem box27641_13_gram26_run0_eq : (box27641_13_gram24_right.bind (run row27641Orientation.signs 32 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a940762071a970a97398a0876072706297817681762171a970a97193978171a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195)) = box27641_13_gram26_run0 := by decide +kernel

private def box27641_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram26_run0.bind (run row27641Orientation.signs 19 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a9407620))).map Grid.toRows)
private def box27641_13_gram26_run32 : Option (Grid 12) := box27641_13_gram26_run32Rows.map Grid.ofRows
private theorem box27641_13_gram26_run32_eq : (box27641_13_gram26_run0.bind (run row27641Orientation.signs 19 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a9407620)) = box27641_13_gram26_run32 := by decide +kernel

private theorem box27641_13_gram26_run : box27641_13_gram24_right.bind (run row27641Orientation.signs 51 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a940762071a970a97398a0876072706297817681762171a970a97193978171a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195) = box27641_13_gram26_run32 :=
  run_from_eq row27641Orientation.signs 32 19 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a940762071a970a97398a0876072706297817681762171a970a97193978171a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195 box27641_13_gram26_run0_eq (box27641_13_gram26_run32_eq)

def box27641_13_gram26 : Tree 12 := .close 51 0x8761867071307620612073a971a970a9609460727062978176819671a341a1907190a940762071a970a97398a0876072706297817681762171a970a97193978171a973987193978171bab7a973987193978171bab7a97398719386b1978171bab7a9ba95b195
private theorem box27641_13_gram26_checked : box27641_13_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram26_run (by decide +kernel)

def box27641_13_gram24 : Tree 12 := .split 17 0x719397a87398a89797a8a89797a8a98760948691a841403181934391a09180919031 5 9 (-95199286877499) box27641_13_gram25 box27641_13_gram26
private theorem box27641_13_gram24_checked : box27641_13_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram24_run box27641_13_gram24_left_eq box27641_13_gram24_right_eq box27641_13_gram25_checked box27641_13_gram26_checked

private def box27641_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram23_right.bind (run row27641Orientation.signs 25 0x706276b1b76176206120b7a971a970a997a8a897a987ba956094a841a0414031b195a19584938193719396b14391a0919031))).map Grid.toRows)
private def box27641_13_gram27_run0 : Option (Grid 12) := box27641_13_gram27_run0Rows.map Grid.ofRows
private theorem box27641_13_gram27_run0_eq : (box27641_13_gram23_right.bind (run row27641Orientation.signs 25 0x706276b1b76176206120b7a971a970a997a8a897a987ba956094a841a0414031b195a19584938193719396b14391a0919031)) = box27641_13_gram27_run0 := by decide +kernel

private theorem box27641_13_gram27_run : box27641_13_gram23_right.bind (run row27641Orientation.signs 25 0x706276b1b76176206120b7a971a970a997a8a897a987ba956094a841a0414031b195a19584938193719396b14391a0919031) = box27641_13_gram27_run0 :=
  box27641_13_gram27_run0_eq

def box27641_13_gram27 : Tree 12 := .close 25 0x706276b1b76176206120b7a971a970a997a8a897a987ba956094a841a0414031b195a19584938193719396b14391a0919031
private theorem box27641_13_gram27_checked : box27641_13_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram27_run (by decide +kernel)

def box27641_13_gram23 : Tree 12 := .split 8 0x86b9b8a971a5a84175a9b895a1958593 1 9 (111127465677088) box27641_13_gram24 box27641_13_gram27
private theorem box27641_13_gram23_checked : box27641_13_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram23_run box27641_13_gram23_left_eq box27641_13_gram23_right_eq box27641_13_gram24_checked box27641_13_gram27_checked

private def box27641_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram22_right.bind (run row27641Orientation.signs 4 0xa897b895a1958593))).map Grid.toRows)
private def box27641_13_gram28_run0 : Option (Grid 12) := box27641_13_gram28_run0Rows.map Grid.ofRows
private theorem box27641_13_gram28_run0_eq : (box27641_13_gram22_right.bind (run row27641Orientation.signs 4 0xa897b895a1958593)) = box27641_13_gram28_run0 := by decide +kernel

private theorem box27641_13_gram28_run : box27641_13_gram22_right.bind (run row27641Orientation.signs 4 0xa897b895a1958593) = box27641_13_gram28_run0 :=
  box27641_13_gram28_run0_eq

private def box27641_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram28_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27641_13_gram28_left : Option (Grid 12) := box27641_13_gram28_leftRows.map Grid.ofRows
private theorem box27641_13_gram28_left_eq : splitChild? row27641Orientation.signs box27641_13_gram28_run0 0 0 1 9 (111127465677088) false = box27641_13_gram28_left := by decide +kernel

private def box27641_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram28_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27641_13_gram28_right : Option (Grid 12) := box27641_13_gram28_rightRows.map Grid.ofRows
private theorem box27641_13_gram28_right_eq : splitChild? row27641Orientation.signs box27641_13_gram28_run0 0 0 1 9 (111127465677088) true = box27641_13_gram28_right := by decide +kernel

private def box27641_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram28_left.bind (run row27641Orientation.signs 11 0x719397a87398a89797a88091a8414031819343919031))).map Grid.toRows)
private def box27641_13_gram29_run0 : Option (Grid 12) := box27641_13_gram29_run0Rows.map Grid.ofRows
private theorem box27641_13_gram29_run0_eq : (box27641_13_gram28_left.bind (run row27641Orientation.signs 11 0x719397a87398a89797a88091a8414031819343919031)) = box27641_13_gram29_run0 := by decide +kernel

private theorem box27641_13_gram29_run : box27641_13_gram28_left.bind (run row27641Orientation.signs 11 0x719397a87398a89797a88091a8414031819343919031) = box27641_13_gram29_run0 :=
  box27641_13_gram29_run0_eq

private def box27641_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram29_run0 0 0 5 9 (-75908716941736) false).map Grid.toRows)
private def box27641_13_gram29_left : Option (Grid 12) := box27641_13_gram29_leftRows.map Grid.ofRows
private theorem box27641_13_gram29_left_eq : splitChild? row27641Orientation.signs box27641_13_gram29_run0 0 0 5 9 (-75908716941736) false = box27641_13_gram29_left := by decide +kernel

private def box27641_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram29_run0 0 0 5 9 (-75908716941736) true).map Grid.toRows)
private def box27641_13_gram29_right : Option (Grid 12) := box27641_13_gram29_rightRows.map Grid.ofRows
private theorem box27641_13_gram29_right_eq : splitChild? row27641Orientation.signs box27641_13_gram29_run0 0 0 5 9 (-75908716941736) true = box27641_13_gram29_right := by decide +kernel

private def box27641_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195))).map Grid.toRows)
private def box27641_13_gram30_run0 : Option (Grid 12) := box27641_13_gram30_run0Rows.map Grid.ofRows
private theorem box27641_13_gram30_run0_eq : (box27641_13_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195)) = box27641_13_gram30_run0 := by decide +kernel

private theorem box27641_13_gram30_run : box27641_13_gram29_left.bind (run row27641Orientation.signs 2 0x86b9a195) = box27641_13_gram30_run0 :=
  box27641_13_gram30_run0_eq

private def box27641_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram30_run0 0 0 1 9 (101966404723560) false).map Grid.toRows)
private def box27641_13_gram30_left : Option (Grid 12) := box27641_13_gram30_leftRows.map Grid.ofRows
private theorem box27641_13_gram30_left_eq : splitChild? row27641Orientation.signs box27641_13_gram30_run0 0 0 1 9 (101966404723560) false = box27641_13_gram30_left := by decide +kernel

private def box27641_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram30_run0 0 0 1 9 (101966404723560) true).map Grid.toRows)
private def box27641_13_gram30_right : Option (Grid 12) := box27641_13_gram30_rightRows.map Grid.ofRows
private theorem box27641_13_gram30_right_eq : splitChild? row27641Orientation.signs box27641_13_gram30_run0 0 0 1 9 (101966404723560) true = box27641_13_gram30_right := by decide +kernel

private def box27641_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram30_left.bind (run row27641Orientation.signs 32 0x926192a0a2902160923061203210a987a28760949654a0545491928182616051a84186414031218021606120609496545493819386918491549153914391a091809150919031))).map Grid.toRows)
private def box27641_13_gram31_run0 : Option (Grid 12) := box27641_13_gram31_run0Rows.map Grid.ofRows
private theorem box27641_13_gram31_run0_eq : (box27641_13_gram30_left.bind (run row27641Orientation.signs 32 0x926192a0a2902160923061203210a987a28760949654a0545491928182616051a84186414031218021606120609496545493819386918491549153914391a091809150919031)) = box27641_13_gram31_run0 := by decide +kernel

private def box27641_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram31_run0.bind (run row27641Orientation.signs 3 0x926192a0a290))).map Grid.toRows)
private def box27641_13_gram31_run32 : Option (Grid 12) := box27641_13_gram31_run32Rows.map Grid.ofRows
private theorem box27641_13_gram31_run32_eq : (box27641_13_gram31_run0.bind (run row27641Orientation.signs 3 0x926192a0a290)) = box27641_13_gram31_run32 := by decide +kernel

private theorem box27641_13_gram31_run : box27641_13_gram30_left.bind (run row27641Orientation.signs 35 0x926192a0a2902160923061203210a987a28760949654a0545491928182616051a84186414031218021606120609496545493819386918491549153914391a091809150919031) = box27641_13_gram31_run32 :=
  run_from_eq row27641Orientation.signs 32 3 0x926192a0a2902160923061203210a987a28760949654a0545491928182616051a84186414031218021606120609496545493819386918491549153914391a091809150919031 box27641_13_gram31_run0_eq (box27641_13_gram31_run32_eq)

def box27641_13_gram31 : Tree 12 := .close 35 0x926192a0a2902160923061203210a987a28760949654a0545491928182616051a84186414031218021606120609496545493819386918491549153914391a091809150919031
private theorem box27641_13_gram31_checked : box27641_13_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram31_run (by decide +kernel)

private def box27641_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a98771a56094719386b1a091a8417598b895b19585938493819396b186915391439140919031))).map Grid.toRows)
private def box27641_13_gram32_run0 : Option (Grid 12) := box27641_13_gram32_run0Rows.map Grid.ofRows
private theorem box27641_13_gram32_run0_eq : (box27641_13_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a98771a56094719386b1a091a8417598b895b19585938493819396b186915391439140919031)) = box27641_13_gram32_run0 := by decide +kernel

private theorem box27641_13_gram32_run : box27641_13_gram30_right.bind (run row27641Orientation.signs 24 0x7062768171a970a997a8a98771a56094719386b1a091a8417598b895b19585938493819396b186915391439140919031) = box27641_13_gram32_run0 :=
  box27641_13_gram32_run0_eq

def box27641_13_gram32 : Tree 12 := .close 24 0x7062768171a970a997a8a98771a56094719386b1a091a8417598b895b19585938493819396b186915391439140919031
private theorem box27641_13_gram32_checked : box27641_13_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram32_run (by decide +kernel)

def box27641_13_gram30 : Tree 12 := .split 2 0x86b9a195 1 9 (101966404723560) box27641_13_gram31 box27641_13_gram32
private theorem box27641_13_gram30_checked : box27641_13_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram30_run box27641_13_gram30_left_eq box27641_13_gram30_right_eq box27641_13_gram31_checked box27641_13_gram32_checked

private def box27641_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram29_right.bind (run row27641Orientation.signs 20 0xa087a09570627681612086b971a56094965486915491a84186b97598b895a1955493859153915091))).map Grid.toRows)
private def box27641_13_gram33_run0 : Option (Grid 12) := box27641_13_gram33_run0Rows.map Grid.ofRows
private theorem box27641_13_gram33_run0_eq : (box27641_13_gram29_right.bind (run row27641Orientation.signs 20 0xa087a09570627681612086b971a56094965486915491a84186b97598b895a1955493859153915091)) = box27641_13_gram33_run0 := by decide +kernel

private theorem box27641_13_gram33_run : box27641_13_gram29_right.bind (run row27641Orientation.signs 20 0xa087a09570627681612086b971a56094965486915491a84186b97598b895a1955493859153915091) = box27641_13_gram33_run0 :=
  box27641_13_gram33_run0_eq

def box27641_13_gram33 : Tree 12 := .close 20 0xa087a09570627681612086b971a56094965486915491a84186b97598b895a1955493859153915091
private theorem box27641_13_gram33_checked : box27641_13_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram33_run (by decide +kernel)

def box27641_13_gram29 : Tree 12 := .split 11 0x719397a87398a89797a88091a8414031819343919031 5 9 (-75908716941736) box27641_13_gram30 box27641_13_gram33
private theorem box27641_13_gram29_checked : box27641_13_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram29_run box27641_13_gram29_left_eq box27641_13_gram29_right_eq box27641_13_gram30_checked box27641_13_gram33_checked

private def box27641_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram28_right.bind (run row27641Orientation.signs 32 0x80a7a897a087706276818641612071bab7a997a8a897ba9560947193869196417190612070a997a8a9876094a841403186b9b195a1958493819396b14391a09180919031))).map Grid.toRows)
private def box27641_13_gram34_run0 : Option (Grid 12) := box27641_13_gram34_run0Rows.map Grid.ofRows
private theorem box27641_13_gram34_run0_eq : (box27641_13_gram28_right.bind (run row27641Orientation.signs 32 0x80a7a897a087706276818641612071bab7a997a8a897ba9560947193869196417190612070a997a8a9876094a841403186b9b195a1958493819396b14391a09180919031)) = box27641_13_gram34_run0 := by decide +kernel

private def box27641_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram34_run0.bind (run row27641Orientation.signs 2 0x80a7a897))).map Grid.toRows)
private def box27641_13_gram34_run32 : Option (Grid 12) := box27641_13_gram34_run32Rows.map Grid.ofRows
private theorem box27641_13_gram34_run32_eq : (box27641_13_gram34_run0.bind (run row27641Orientation.signs 2 0x80a7a897)) = box27641_13_gram34_run32 := by decide +kernel

private theorem box27641_13_gram34_run : box27641_13_gram28_right.bind (run row27641Orientation.signs 34 0x80a7a897a087706276818641612071bab7a997a8a897ba9560947193869196417190612070a997a8a9876094a841403186b9b195a1958493819396b14391a09180919031) = box27641_13_gram34_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x80a7a897a087706276818641612071bab7a997a8a897ba9560947193869196417190612070a997a8a9876094a841403186b9b195a1958493819396b14391a09180919031 box27641_13_gram34_run0_eq (box27641_13_gram34_run32_eq)

def box27641_13_gram34 : Tree 12 := .close 34 0x80a7a897a087706276818641612071bab7a997a8a897ba9560947193869196417190612070a997a8a9876094a841403186b9b195a1958493819396b14391a09180919031
private theorem box27641_13_gram34_checked : box27641_13_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram34_run (by decide +kernel)

def box27641_13_gram28 : Tree 12 := .split 4 0xa897b895a1958593 1 9 (111127465677088) box27641_13_gram29 box27641_13_gram34
private theorem box27641_13_gram28_checked : box27641_13_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram28_run box27641_13_gram28_left_eq box27641_13_gram28_right_eq box27641_13_gram29_checked box27641_13_gram34_checked

def box27641_13_gram22 : Tree 12 := .split 9 0x7183739897a8a051a841a195819396b15091 5 9 (-85554001909617) box27641_13_gram23 box27641_13_gram28
private theorem box27641_13_gram22_checked : box27641_13_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram22_run box27641_13_gram22_left_eq box27641_13_gram22_right_eq box27641_13_gram23_checked box27641_13_gram28_checked

def box27641_13_gram10 : Tree 12 := .split 1 0x85a9 1 9 (92805343770032) box27641_13_gram11 box27641_13_gram22
private theorem box27641_13_gram10_checked : box27641_13_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram10_run box27641_13_gram10_left_eq box27641_13_gram10_right_eq box27641_13_gram11_checked box27641_13_gram22_checked

private theorem box27641_13_gram35_run : box27641_13_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_13_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_13_gram9_right

private def box27641_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram9_right 0 0 1 9 (92805343770032) false).map Grid.toRows)
private def box27641_13_gram35_left : Option (Grid 12) := box27641_13_gram35_leftRows.map Grid.ofRows
private theorem box27641_13_gram35_left_eq : splitChild? row27641Orientation.signs box27641_13_gram9_right 0 0 1 9 (92805343770032) false = box27641_13_gram35_left := by decide +kernel

private def box27641_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram9_right 0 0 1 9 (92805343770032) true).map Grid.toRows)
private def box27641_13_gram35_right : Option (Grid 12) := box27641_13_gram35_rightRows.map Grid.ofRows
private theorem box27641_13_gram35_right_eq : splitChild? row27641Orientation.signs box27641_13_gram9_right 0 0 1 9 (92805343770032) true = box27641_13_gram35_right := by decide +kernel

private def box27641_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram35_left.bind (run row27641Orientation.signs 18 0x659195619651651061a4a1946094a96496a1a691a65160514031a1954391509196419041))).map Grid.toRows)
private def box27641_13_gram36_run0 : Option (Grid 12) := box27641_13_gram36_run0Rows.map Grid.ofRows
private theorem box27641_13_gram36_run0_eq : (box27641_13_gram35_left.bind (run row27641Orientation.signs 18 0x659195619651651061a4a1946094a96496a1a691a65160514031a1954391509196419041)) = box27641_13_gram36_run0 := by decide +kernel

private theorem box27641_13_gram36_run : box27641_13_gram35_left.bind (run row27641Orientation.signs 18 0x659195619651651061a4a1946094a96496a1a691a65160514031a1954391509196419041) = box27641_13_gram36_run0 :=
  box27641_13_gram36_run0_eq

def box27641_13_gram36 : Tree 12 := .close 18 0x659195619651651061a4a1946094a96496a1a691a65160514031a1954391509196419041
private theorem box27641_13_gram36_checked : box27641_13_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram36_run (by decide +kernel)

private def box27641_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram35_right.bind (run row27641Orientation.signs 7 0x5061a0516094819396b150919031))).map Grid.toRows)
private def box27641_13_gram37_run0 : Option (Grid 12) := box27641_13_gram37_run0Rows.map Grid.ofRows
private theorem box27641_13_gram37_run0_eq : (box27641_13_gram35_right.bind (run row27641Orientation.signs 7 0x5061a0516094819396b150919031)) = box27641_13_gram37_run0 := by decide +kernel

private theorem box27641_13_gram37_run : box27641_13_gram35_right.bind (run row27641Orientation.signs 7 0x5061a0516094819396b150919031) = box27641_13_gram37_run0 :=
  box27641_13_gram37_run0_eq

private def box27641_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram37_run0 0 0 5 9 (-46972862038091) false).map Grid.toRows)
private def box27641_13_gram37_left : Option (Grid 12) := box27641_13_gram37_leftRows.map Grid.ofRows
private theorem box27641_13_gram37_left_eq : splitChild? row27641Orientation.signs box27641_13_gram37_run0 0 0 5 9 (-46972862038091) false = box27641_13_gram37_left := by decide +kernel

private def box27641_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram37_run0 0 0 5 9 (-46972862038091) true).map Grid.toRows)
private def box27641_13_gram37_right : Option (Grid 12) := box27641_13_gram37_rightRows.map Grid.ofRows
private theorem box27641_13_gram37_right_eq : splitChild? row27641Orientation.signs box27641_13_gram37_run0 0 0 5 9 (-46972862038091) true = box27641_13_gram37_right := by decide +kernel

private def box27641_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram37_left.bind (run row27641Orientation.signs 13 0x718397a875987398a89797a8a897a051a84186b9b895a1958593))).map Grid.toRows)
private def box27641_13_gram38_run0 : Option (Grid 12) := box27641_13_gram38_run0Rows.map Grid.ofRows
private theorem box27641_13_gram38_run0_eq : (box27641_13_gram37_left.bind (run row27641Orientation.signs 13 0x718397a875987398a89797a8a897a051a84186b9b895a1958593)) = box27641_13_gram38_run0 := by decide +kernel

private theorem box27641_13_gram38_run : box27641_13_gram37_left.bind (run row27641Orientation.signs 13 0x718397a875987398a89797a8a897a051a84186b9b895a1958593) = box27641_13_gram38_run0 :=
  box27641_13_gram38_run0_eq

private def box27641_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram38_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27641_13_gram38_left : Option (Grid 12) := box27641_13_gram38_leftRows.map Grid.ofRows
private theorem box27641_13_gram38_left_eq : splitChild? row27641Orientation.signs box27641_13_gram38_run0 0 0 1 9 (111127465677088) false = box27641_13_gram38_left := by decide +kernel

private def box27641_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram38_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27641_13_gram38_right : Option (Grid 12) := box27641_13_gram38_rightRows.map Grid.ofRows
private theorem box27641_13_gram38_right_eq : splitChild? row27641Orientation.signs box27641_13_gram38_run0 0 0 1 9 (111127465677088) true = box27641_13_gram38_right := by decide +kernel

private def box27641_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram38_left.bind (run row27641Orientation.signs 23 0xa08770627681612086b971a5b89560949654a841403154907598a195a09581938691859154914391809150919031))).map Grid.toRows)
private def box27641_13_gram39_run0 : Option (Grid 12) := box27641_13_gram39_run0Rows.map Grid.ofRows
private theorem box27641_13_gram39_run0_eq : (box27641_13_gram38_left.bind (run row27641Orientation.signs 23 0xa08770627681612086b971a5b89560949654a841403154907598a195a09581938691859154914391809150919031)) = box27641_13_gram39_run0 := by decide +kernel

private theorem box27641_13_gram39_run : box27641_13_gram38_left.bind (run row27641Orientation.signs 23 0xa08770627681612086b971a5b89560949654a841403154907598a195a09581938691859154914391809150919031) = box27641_13_gram39_run0 :=
  box27641_13_gram39_run0_eq

def box27641_13_gram39 : Tree 12 := .close 23 0xa08770627681612086b971a5b89560949654a841403154907598a195a09581938691859154914391809150919031
private theorem box27641_13_gram39_checked : box27641_13_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram39_run (by decide +kernel)

private def box27641_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram38_right.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a875987398a89771a5609471938691964160212160612075a997a875987398a897a987609480919781a841403171a5b195a19584938193719396b14391a0919031))).map Grid.toRows)
private def box27641_13_gram40_run0 : Option (Grid 12) := box27641_13_gram40_run0Rows.map Grid.ofRows
private theorem box27641_13_gram40_run0_eq : (box27641_13_gram38_right.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a875987398a89771a5609471938691964160212160612075a997a875987398a897a987609480919781a841403171a5b195a19584938193719396b14391a0919031)) = box27641_13_gram40_run0 := by decide +kernel

private def box27641_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram40_run0.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a8))).map Grid.toRows)
private def box27641_13_gram40_run32 : Option (Grid 12) := box27641_13_gram40_run32Rows.map Grid.ofRows
private theorem box27641_13_gram40_run32_eq : (box27641_13_gram40_run0.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a8)) = box27641_13_gram40_run32 := by decide +kernel

private def box27641_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram40_run32.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691))).map Grid.toRows)
private def box27641_13_gram40_run64 : Option (Grid 12) := box27641_13_gram40_run64Rows.map Grid.ofRows
private theorem box27641_13_gram40_run64_eq : (box27641_13_gram40_run32.bind (run row27641Orientation.signs 32 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691)) = box27641_13_gram40_run64 := by decide +kernel

private def box27641_13_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram40_run64.bind (run row27641Orientation.signs 1 0xa087))).map Grid.toRows)
private def box27641_13_gram40_run96 : Option (Grid 12) := box27641_13_gram40_run96Rows.map Grid.ofRows
private theorem box27641_13_gram40_run96_eq : (box27641_13_gram40_run64.bind (run row27641Orientation.signs 1 0xa087)) = box27641_13_gram40_run96 := by decide +kernel

private theorem box27641_13_gram40_run : box27641_13_gram38_right.bind (run row27641Orientation.signs 97 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a875987398a89771a5609471938691964160212160612075a997a875987398a897a987609480919781a841403171a5b195a19584938193719396b14391a0919031) = box27641_13_gram40_run96 :=
  run_from_eq row27641Orientation.signs 32 65 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a875987398a89771a5609471938691964160212160612075a997a875987398a897a987609480919781a841403171a5b195a19584938193719396b14391a0919031 box27641_13_gram40_run0_eq (run_from_eq row27641Orientation.signs 32 33 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a8 box27641_13_gram40_run32_eq (run_from_eq row27641Orientation.signs 32 1 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691 box27641_13_gram40_run64_eq (box27641_13_gram40_run96_eq)))

def box27641_13_gram40 : Tree 12 := .close 97 0xa08780a3a0927062a09176819261a841a341603192a0a290a19021306310321071bab7a932a970a997a8a398a897a287a08792b671a5ba95b795a195719370628691639197817681b2618261a8418641a341634192316021a1902160a9406120a08771a5609471937062869197817681964186416021216092306120321075a997a875987398a89771a5609471938691964160212160612075a997a875987398a897a987609480919781a841403171a5b195a19584938193719396b14391a0919031
private theorem box27641_13_gram40_checked : box27641_13_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram40_run (by decide +kernel)

def box27641_13_gram38 : Tree 12 := .split 13 0x718397a875987398a89797a8a897a051a84186b9b895a1958593 1 9 (111127465677088) box27641_13_gram39 box27641_13_gram40
private theorem box27641_13_gram38_checked : box27641_13_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram38_run box27641_13_gram38_left_eq box27641_13_gram38_right_eq box27641_13_gram39_checked box27641_13_gram40_checked

private def box27641_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram37_right.bind (run row27641Orientation.signs 17 0x7598618486b186917398b895854186b996545491549097a8b895b195a19585935091))).map Grid.toRows)
private def box27641_13_gram41_run0 : Option (Grid 12) := box27641_13_gram41_run0Rows.map Grid.ofRows
private theorem box27641_13_gram41_run0_eq : (box27641_13_gram37_right.bind (run row27641Orientation.signs 17 0x7598618486b186917398b895854186b996545491549097a8b895b195a19585935091)) = box27641_13_gram41_run0 := by decide +kernel

private theorem box27641_13_gram41_run : box27641_13_gram37_right.bind (run row27641Orientation.signs 17 0x7598618486b186917398b895854186b996545491549097a8b895b195a19585935091) = box27641_13_gram41_run0 :=
  box27641_13_gram41_run0_eq

private def box27641_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram41_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27641_13_gram41_left : Option (Grid 12) := box27641_13_gram41_leftRows.map Grid.ofRows
private theorem box27641_13_gram41_left_eq : splitChild? row27641Orientation.signs box27641_13_gram41_run0 0 0 1 9 (111127465677088) false = box27641_13_gram41_left := by decide +kernel

private def box27641_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_13_gram41_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27641_13_gram41_right : Option (Grid 12) := box27641_13_gram41_rightRows.map Grid.ofRows
private theorem box27641_13_gram41_right_eq : splitChild? row27641Orientation.signs box27641_13_gram41_run0 0 0 1 9 (111127465677088) true = box27641_13_gram41_right := by decide +kernel

private def box27641_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram41_left.bind (run row27641Orientation.signs 8 0x916565a461949654a691659154919681))).map Grid.toRows)
private def box27641_13_gram42_run0 : Option (Grid 12) := box27641_13_gram42_run0Rows.map Grid.ofRows
private theorem box27641_13_gram42_run0_eq : (box27641_13_gram41_left.bind (run row27641Orientation.signs 8 0x916565a461949654a691659154919681)) = box27641_13_gram42_run0 := by decide +kernel

private theorem box27641_13_gram42_run : box27641_13_gram41_left.bind (run row27641Orientation.signs 8 0x916565a461949654a691659154919681) = box27641_13_gram42_run0 :=
  box27641_13_gram42_run0_eq

def box27641_13_gram42 : Tree 12 := .close 8 0x916565a461949654a691659154919681
private theorem box27641_13_gram42_checked : box27641_13_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box27641_13_gram42_run (by decide +kernel)

private def box27641_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_13_gram41_right.bind (run row27641Orientation.signs 25 0xa087a895a095a964859370628091a68176815061a65153416120a89771a5a195609481937183869154914391409196819031))).map Grid.toRows)
private def box27641_13_gram43_run0 : Option (Grid 12) := box27641_13_gram43_run0Rows.map Grid.ofRows
private theorem box27641_13_gram43_run0_eq : (box27641_13_gram41_right.bind (run row27641Orientation.signs 25 0xa087a895a095a964859370628091a68176815061a65153416120a89771a5a195609481937183869154914391409196819031)) = box27641_13_gram43_run0 := by decide +kernel

private theorem box27641_13_gram43_run : box27641_13_gram41_right.bind (run row27641Orientation.signs 25 0xa087a895a095a964859370628091a68176815061a65153416120a89771a5a195609481937183869154914391409196819031) = box27641_13_gram43_run0 :=
  box27641_13_gram43_run0_eq

def box27641_13_gram43 : Tree 12 := .close 25 0xa087a895a095a964859370628091a68176815061a65153416120a89771a5a195609481937183869154914391409196819031
private theorem box27641_13_gram43_checked : box27641_13_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27641_13_gram43_run (by decide +kernel)

def box27641_13_gram41 : Tree 12 := .split 17 0x7598618486b186917398b895854186b996545491549097a8b895b195a19585935091 1 9 (111127465677088) box27641_13_gram42 box27641_13_gram43
private theorem box27641_13_gram41_checked : box27641_13_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram41_run box27641_13_gram41_left_eq box27641_13_gram41_right_eq box27641_13_gram42_checked box27641_13_gram43_checked

def box27641_13_gram37 : Tree 12 := .split 7 0x5061a0516094819396b150919031 5 9 (-46972862038091) box27641_13_gram38 box27641_13_gram41
private theorem box27641_13_gram37_checked : box27641_13_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram37_run box27641_13_gram37_left_eq box27641_13_gram37_right_eq box27641_13_gram38_checked box27641_13_gram41_checked

def box27641_13_gram35 : Tree 12 := .split 0 0x0 1 9 (92805343770032) box27641_13_gram36 box27641_13_gram37
private theorem box27641_13_gram35_checked : box27641_13_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_13_gram35_run box27641_13_gram35_left_eq box27641_13_gram35_right_eq box27641_13_gram36_checked box27641_13_gram37_checked

def box27641_13_gram9 : Tree 12 := .split 2 0x8531a194 5 9 (-66263431973854) box27641_13_gram10 box27641_13_gram35
theorem box27641_13_gram9_checked : box27641_13_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_13_gram9_run box27641_13_gram9_left_eq box27641_13_gram9_right_eq box27641_13_gram10_checked box27641_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
