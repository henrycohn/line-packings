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
private def box27029_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram11_left.bind (run row27029Orientation.signs 32 0x64a921b0a451b251b051502121b05410b251b051502121b0b2514251b051502121b0541050b1b031b041b43195baba75b175a175b4a1b751b45154a1a451b251b0515021a1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_11_gram12_run0 : Option (Grid 12) := box27029_11_gram12_run0Rows.map Grid.ofRows
private theorem box27029_11_gram12_run0_eq : (box27029_11_gram11_left.bind (run row27029Orientation.signs 32 0x64a921b0a451b251b051502121b05410b251b051502121b0b2514251b051502121b0541050b1b031b041b43195baba75b175a175b4a1b751b45154a1a451b251b0515021a1b571b521b5ba75b175b781b751)) = box27029_11_gram12_run0 := by decide +kernel

private def box27029_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram12_run0.bind (run row27029Orientation.signs 9 0x64a921b0a451b251b051502121b05410b251))).map Grid.toRows)
private def box27029_11_gram12_run32 : Option (Grid 12) := box27029_11_gram12_run32Rows.map Grid.ofRows
private theorem box27029_11_gram12_run32_eq : (box27029_11_gram12_run0.bind (run row27029Orientation.signs 9 0x64a921b0a451b251b051502121b05410b251)) = box27029_11_gram12_run32 := by decide +kernel

private theorem box27029_11_gram12_run : box27029_11_gram11_left.bind (run row27029Orientation.signs 41 0x64a921b0a451b251b051502121b05410b251b051502121b0b2514251b051502121b0541050b1b031b041b43195baba75b175a175b4a1b751b45154a1a451b251b0515021a1b571b521b5ba75b175b781b751) = box27029_11_gram12_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x64a921b0a451b251b051502121b05410b251b051502121b0b2514251b051502121b0541050b1b031b041b43195baba75b175a175b4a1b751b45154a1a451b251b0515021a1b571b521b5ba75b175b781b751 box27029_11_gram12_run0_eq (box27029_11_gram12_run32_eq)

private def box27029_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram12_run32 0 0 3 11 (-61556675618417) false).map Grid.toRows)
private def box27029_11_gram12_left : Option (Grid 12) := box27029_11_gram12_leftRows.map Grid.ofRows
private theorem box27029_11_gram12_left_eq : splitChild? row27029Orientation.signs box27029_11_gram12_run32 0 0 3 11 (-61556675618417) false = box27029_11_gram12_left := by decide +kernel

private def box27029_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram12_run32 0 0 3 11 (-61556675618417) true).map Grid.toRows)
private def box27029_11_gram12_right : Option (Grid 12) := box27029_11_gram12_rightRows.map Grid.ofRows
private theorem box27029_11_gram12_right_eq : splitChild? row27029Orientation.signs box27029_11_gram12_run32 0 0 3 11 (-61556675618417) true = box27029_11_gram12_right := by decide +kernel

private def box27029_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram12_left.bind (run row27029Orientation.signs 6 0x321074a573a5a3b873b8a341))).map Grid.toRows)
private def box27029_11_gram13_run0 : Option (Grid 12) := box27029_11_gram13_run0Rows.map Grid.ofRows
private theorem box27029_11_gram13_run0_eq : (box27029_11_gram12_left.bind (run row27029Orientation.signs 6 0x321074a573a5a3b873b8a341)) = box27029_11_gram13_run0 := by decide +kernel

private theorem box27029_11_gram13_run : box27029_11_gram12_left.bind (run row27029Orientation.signs 6 0x321074a573a5a3b873b8a341) = box27029_11_gram13_run0 :=
  box27029_11_gram13_run0_eq

private def box27029_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram13_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27029_11_gram13_left : Option (Grid 12) := box27029_11_gram13_leftRows.map Grid.ofRows
private theorem box27029_11_gram13_left_eq : splitChild? row27029Orientation.signs box27029_11_gram13_run0 0 0 3 11 (-79587028225077) false = box27029_11_gram13_left := by decide +kernel

private def box27029_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram13_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27029_11_gram13_right : Option (Grid 12) := box27029_11_gram13_rightRows.map Grid.ofRows
private theorem box27029_11_gram13_right_eq : splitChild? row27029Orientation.signs box27029_11_gram13_run0 0 0 3 11 (-79587028225077) true = box27029_11_gram13_right := by decide +kernel

private def box27029_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram13_left.bind (run row27029Orientation.signs 6 0xba73a341b731a431a3b873b8))).map Grid.toRows)
private def box27029_11_gram14_run0 : Option (Grid 12) := box27029_11_gram14_run0Rows.map Grid.ofRows
private theorem box27029_11_gram14_run0_eq : (box27029_11_gram13_left.bind (run row27029Orientation.signs 6 0xba73a341b731a431a3b873b8)) = box27029_11_gram14_run0 := by decide +kernel

private theorem box27029_11_gram14_run : box27029_11_gram13_left.bind (run row27029Orientation.signs 6 0xba73a341b731a431a3b873b8) = box27029_11_gram14_run0 :=
  box27029_11_gram14_run0_eq

def box27029_11_gram14 : Tree 12 := .close 6 0xba73a341b731a431a3b873b8
private theorem box27029_11_gram14_checked : box27029_11_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram14_run (by decide +kernel)

private def box27029_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram13_right.bind (run row27029Orientation.signs 32 0x92b69253b943b9629352b471b751b731b4315310321092b6b29671b5b17593549254b9a395a3b781743142315021213054105310b21093b474b381b3a3b132b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram15_run0 : Option (Grid 12) := box27029_11_gram15_run0Rows.map Grid.ofRows
private theorem box27029_11_gram15_run0_eq : (box27029_11_gram13_right.bind (run row27029Orientation.signs 32 0x92b69253b943b9629352b471b751b731b4315310321092b6b29671b5b17593549254b9a395a3b781743142315021213054105310b21093b474b381b3a3b132b150b1b431b031)) = box27029_11_gram15_run0 := by decide +kernel

private def box27029_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram15_run0.bind (run row27029Orientation.signs 3 0x92b69253b943))).map Grid.toRows)
private def box27029_11_gram15_run32 : Option (Grid 12) := box27029_11_gram15_run32Rows.map Grid.ofRows
private theorem box27029_11_gram15_run32_eq : (box27029_11_gram15_run0.bind (run row27029Orientation.signs 3 0x92b69253b943)) = box27029_11_gram15_run32 := by decide +kernel

private theorem box27029_11_gram15_run : box27029_11_gram13_right.bind (run row27029Orientation.signs 35 0x92b69253b943b9629352b471b751b731b4315310321092b6b29671b5b17593549254b9a395a3b781743142315021213054105310b21093b474b381b3a3b132b150b1b431b031) = box27029_11_gram15_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0x92b69253b943b9629352b471b751b731b4315310321092b6b29671b5b17593549254b9a395a3b781743142315021213054105310b21093b474b381b3a3b132b150b1b431b031 box27029_11_gram15_run0_eq (box27029_11_gram15_run32_eq)

def box27029_11_gram15 : Tree 12 := .close 35 0x92b69253b943b9629352b471b751b731b4315310321092b6b29671b5b17593549254b9a395a3b781743142315021213054105310b21093b474b381b3a3b132b150b1b431b031
private theorem box27029_11_gram15_checked : box27029_11_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram15_run (by decide +kernel)

def box27029_11_gram13 : Tree 12 := .split 6 0x321074a573a5a3b873b8a341 3 11 (-79587028225077) box27029_11_gram14 box27029_11_gram15
private theorem box27029_11_gram13_checked : box27029_11_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram13_run box27029_11_gram13_left_eq box27029_11_gram13_right_eq box27029_11_gram14_checked box27029_11_gram15_checked

private def box27029_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram12_right.bind (run row27029Orientation.signs 32 0x54a7a49674a5a694a6b364b3b45363b2a3b132b1a451b251a34174214230213063205410b3105310b210321063b421b360b2b152605232b150b1b431b2314231b0313210))).map Grid.toRows)
private def box27029_11_gram16_run0 : Option (Grid 12) := box27029_11_gram16_run0Rows.map Grid.ofRows
private theorem box27029_11_gram16_run0_eq : (box27029_11_gram12_right.bind (run row27029Orientation.signs 32 0x54a7a49674a5a694a6b364b3b45363b2a3b132b1a451b251a34174214230213063205410b3105310b210321063b421b360b2b152605232b150b1b431b2314231b0313210)) = box27029_11_gram16_run0 := by decide +kernel

private def box27029_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram16_run0.bind (run row27029Orientation.signs 2 0x54a7a496))).map Grid.toRows)
private def box27029_11_gram16_run32 : Option (Grid 12) := box27029_11_gram16_run32Rows.map Grid.ofRows
private theorem box27029_11_gram16_run32_eq : (box27029_11_gram16_run0.bind (run row27029Orientation.signs 2 0x54a7a496)) = box27029_11_gram16_run32 := by decide +kernel

private theorem box27029_11_gram16_run : box27029_11_gram12_right.bind (run row27029Orientation.signs 34 0x54a7a49674a5a694a6b364b3b45363b2a3b132b1a451b251a34174214230213063205410b3105310b210321063b421b360b2b152605232b150b1b431b2314231b0313210) = box27029_11_gram16_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x54a7a49674a5a694a6b364b3b45363b2a3b132b1a451b251a34174214230213063205410b3105310b210321063b421b360b2b152605232b150b1b431b2314231b0313210 box27029_11_gram16_run0_eq (box27029_11_gram16_run32_eq)

def box27029_11_gram16 : Tree 12 := .close 34 0x54a7a49674a5a694a6b364b3b45363b2a3b132b1a451b251a34174214230213063205410b3105310b210321063b421b360b2b152605232b150b1b431b2314231b0313210
private theorem box27029_11_gram16_checked : box27029_11_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram16_run (by decide +kernel)

def box27029_11_gram12 : Tree 12 := .split 41 0x64a921b0a451b251b051502121b05410b251b051502121b0b2514251b051502121b0541050b1b031b041b43195baba75b175a175b4a1b751b45154a1a451b251b0515021a1b571b521b5ba75b175b781b751 3 11 (-61556675618417) box27029_11_gram13 box27029_11_gram16
theorem box27029_11_gram12_checked : box27029_11_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram12_run box27029_11_gram12_left_eq box27029_11_gram12_right_eq box27029_11_gram13_checked box27029_11_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
