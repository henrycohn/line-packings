module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.Bounds

/-! # Gram checks for row 23860 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_8_gram5_run0 : Option (Grid 12) := box23860_8_gram5_run0Rows.map Grid.ofRows
private theorem box23860_8_gram5_run0_eq : (box23860_8_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_8_gram5_run0 := by decide +kernel

private theorem box23860_8_gram5_run : box23860_8_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_8_gram5_run0 :=
  box23860_8_gram5_run0_eq

private def box23860_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram5_run0 0 0 0 5 (164205840361319) false).map Grid.toRows)
private def box23860_8_gram5_left : Option (Grid 12) := box23860_8_gram5_leftRows.map Grid.ofRows
private theorem box23860_8_gram5_left_eq : splitChild? row23860Orientation.signs box23860_8_gram5_run0 0 0 0 5 (164205840361319) false = box23860_8_gram5_left := by decide +kernel

private def box23860_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram5_run0 0 0 0 5 (164205840361319) true).map Grid.toRows)
private def box23860_8_gram5_right : Option (Grid 12) := box23860_8_gram5_rightRows.map Grid.ofRows
private theorem box23860_8_gram5_right_eq : splitChild? row23860Orientation.signs box23860_8_gram5_run0 0 0 0 5 (164205840361319) true = box23860_8_gram5_right := by decide +kernel

private def box23860_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram5_left.bind (run row23860Orientation.signs 32 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a49753956295327532923150219460926091602150614021307420612053104210321073857053605275324051502164b042602150213053103210738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_8_gram6_run0 : Option (Grid 12) := box23860_8_gram6_run0Rows.map Grid.ofRows
private theorem box23860_8_gram6_run0_eq : (box23860_8_gram5_left.bind (run row23860Orientation.signs 32 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a49753956295327532923150219460926091602150614021307420612053104210321073857053605275324051502164b042602150213053103210738560527532b05140515021215065405310)) = box23860_8_gram6_run0 := by decide +kernel

private def box23860_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram6_run0.bind (run row23860Orientation.signs 26 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a4975395629532753292315021))).map Grid.toRows)
private def box23860_8_gram6_run32 : Option (Grid 12) := box23860_8_gram6_run32Rows.map Grid.ofRows
private theorem box23860_8_gram6_run32_eq : (box23860_8_gram6_run0.bind (run row23860Orientation.signs 26 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a4975395629532753292315021)) = box23860_8_gram6_run32 := by decide +kernel

private theorem box23860_8_gram6_run : box23860_8_gram5_left.bind (run row23860Orientation.signs 58 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a49753956295327532923150219460926091602150614021307420612053104210321073857053605275324051502164b042602150213053103210738560527532b05140515021215065405310) = box23860_8_gram6_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a49753956295327532923150219460926091602150614021307420612053104210321073857053605275324051502164b042602150213053103210738560527532b05140515021215065405310 box23860_8_gram6_run0_eq (box23860_8_gram6_run32_eq)

def box23860_8_gram6 : Tree 12 := .close 58 0x97a497539532753274329231432195604260215065402130532053104210321074a994a7738597a49753956295327532923150219460926091602150614021307420612053104210321073857053605275324051502164b042602150213053103210738560527532b05140515021215065405310
private theorem box23860_8_gram6_checked : box23860_8_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram6_run (by decide +kernel)

private def box23860_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram5_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_8_gram7_run0 : Option (Grid 12) := box23860_8_gram7_run0Rows.map Grid.ofRows
private theorem box23860_8_gram7_run0_eq : (box23860_8_gram5_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_8_gram7_run0 := by decide +kernel

private theorem box23860_8_gram7_run : box23860_8_gram5_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_8_gram7_run0 :=
  box23860_8_gram7_run0_eq

private def box23860_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram7_run0 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box23860_8_gram7_left : Option (Grid 12) := box23860_8_gram7_leftRows.map Grid.ofRows
private theorem box23860_8_gram7_left_eq : splitChild? row23860Orientation.signs box23860_8_gram7_run0 0 0 1 11 (88234466724835) false = box23860_8_gram7_left := by decide +kernel

private def box23860_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram7_run0 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box23860_8_gram7_right : Option (Grid 12) := box23860_8_gram7_rightRows.map Grid.ofRows
private theorem box23860_8_gram7_right_eq : splitChild? row23860Orientation.signs box23860_8_gram7_run0 0 0 1 11 (88234466724835) true = box23860_8_gram7_right := by decide +kernel

private def box23860_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1))).map Grid.toRows)
private def box23860_8_gram8_run0 : Option (Grid 12) := box23860_8_gram8_run0Rows.map Grid.ofRows
private theorem box23860_8_gram8_run0_eq : (box23860_8_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1)) = box23860_8_gram8_run0 := by decide +kernel

private theorem box23860_8_gram8_run : box23860_8_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1) = box23860_8_gram8_run0 :=
  box23860_8_gram8_run0_eq

private def box23860_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram8_run0 0 0 0 5 (184828092540515) false).map Grid.toRows)
private def box23860_8_gram8_left : Option (Grid 12) := box23860_8_gram8_leftRows.map Grid.ofRows
private theorem box23860_8_gram8_left_eq : splitChild? row23860Orientation.signs box23860_8_gram8_run0 0 0 0 5 (184828092540515) false = box23860_8_gram8_left := by decide +kernel

private def box23860_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram8_run0 0 0 0 5 (184828092540515) true).map Grid.toRows)
private def box23860_8_gram8_right : Option (Grid 12) := box23860_8_gram8_rightRows.map Grid.ofRows
private theorem box23860_8_gram8_right_eq : splitChild? row23860Orientation.signs box23860_8_gram8_run0 0 0 0 5 (184828092540515) true = box23860_8_gram8_right := by decide +kernel

private def box23860_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_8_gram9_run0 : Option (Grid 12) := box23860_8_gram9_run0Rows.map Grid.ofRows
private theorem box23860_8_gram9_run0_eq : (box23860_8_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_8_gram9_run0 := by decide +kernel

private theorem box23860_8_gram9_run : box23860_8_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_8_gram9_run0 :=
  box23860_8_gram9_run0_eq

private def box23860_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram9_run0 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box23860_8_gram9_left : Option (Grid 12) := box23860_8_gram9_leftRows.map Grid.ofRows
private theorem box23860_8_gram9_left_eq : splitChild? row23860Orientation.signs box23860_8_gram9_run0 0 0 1 11 (76512878925347) false = box23860_8_gram9_left := by decide +kernel

private def box23860_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram9_run0 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box23860_8_gram9_right : Option (Grid 12) := box23860_8_gram9_rightRows.map Grid.ofRows
private theorem box23860_8_gram9_right_eq : splitChild? row23860Orientation.signs box23860_8_gram9_run0 0 0 1 11 (76512878925347) true = box23860_8_gram9_right := by decide +kernel

private def box23860_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram9_left.bind (run row23860Orientation.signs 29 0x73857532738575327385753273857532324073854253753291b0b96094603240738542536052753264b065403240431042534351405154b1b051))).map Grid.toRows)
private def box23860_8_gram10_run0 : Option (Grid 12) := box23860_8_gram10_run0Rows.map Grid.ofRows
private theorem box23860_8_gram10_run0_eq : (box23860_8_gram9_left.bind (run row23860Orientation.signs 29 0x73857532738575327385753273857532324073854253753291b0b96094603240738542536052753264b065403240431042534351405154b1b051)) = box23860_8_gram10_run0 := by decide +kernel

private theorem box23860_8_gram10_run : box23860_8_gram9_left.bind (run row23860Orientation.signs 29 0x73857532738575327385753273857532324073854253753291b0b96094603240738542536052753264b065403240431042534351405154b1b051) = box23860_8_gram10_run0 :=
  box23860_8_gram10_run0_eq

private def box23860_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram10_run0 0 0 0 5 (174516966450917) false).map Grid.toRows)
private def box23860_8_gram10_left : Option (Grid 12) := box23860_8_gram10_leftRows.map Grid.ofRows
private theorem box23860_8_gram10_left_eq : splitChild? row23860Orientation.signs box23860_8_gram10_run0 0 0 0 5 (174516966450917) false = box23860_8_gram10_left := by decide +kernel

private def box23860_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram10_run0 0 0 0 5 (174516966450917) true).map Grid.toRows)
private def box23860_8_gram10_right : Option (Grid 12) := box23860_8_gram10_rightRows.map Grid.ofRows
private theorem box23860_8_gram10_right_eq : splitChild? row23860Orientation.signs box23860_8_gram10_run0 0 0 0 5 (174516966450917) true = box23860_8_gram10_right := by decide +kernel

private def box23860_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram10_left.bind (run row23860Orientation.signs 18 0x97a4975395437432946074a994a7738597a4975374534253954360527532435195305310))).map Grid.toRows)
private def box23860_8_gram11_run0 : Option (Grid 12) := box23860_8_gram11_run0Rows.map Grid.ofRows
private theorem box23860_8_gram11_run0_eq : (box23860_8_gram10_left.bind (run row23860Orientation.signs 18 0x97a4975395437432946074a994a7738597a4975374534253954360527532435195305310)) = box23860_8_gram11_run0 := by decide +kernel

private theorem box23860_8_gram11_run : box23860_8_gram10_left.bind (run row23860Orientation.signs 18 0x97a4975395437432946074a994a7738597a4975374534253954360527532435195305310) = box23860_8_gram11_run0 :=
  box23860_8_gram11_run0_eq

def box23860_8_gram11 : Tree 12 := .close 18 0x97a4975395437432946074a994a7738597a4975374534253954360527532435195305310
private theorem box23860_8_gram11_checked : box23860_8_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram11_run (by decide +kernel)

private def box23860_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram10_right.bind (run row23860Orientation.signs 25 0x215454734273217371434372734274327132324074a994a7738597a497537453425395437532435140519531215095305310))).map Grid.toRows)
private def box23860_8_gram12_run0 : Option (Grid 12) := box23860_8_gram12_run0Rows.map Grid.ofRows
private theorem box23860_8_gram12_run0_eq : (box23860_8_gram10_right.bind (run row23860Orientation.signs 25 0x215454734273217371434372734274327132324074a994a7738597a497537453425395437532435140519531215095305310)) = box23860_8_gram12_run0 := by decide +kernel

private theorem box23860_8_gram12_run : box23860_8_gram10_right.bind (run row23860Orientation.signs 25 0x215454734273217371434372734274327132324074a994a7738597a497537453425395437532435140519531215095305310) = box23860_8_gram12_run0 :=
  box23860_8_gram12_run0_eq

def box23860_8_gram12 : Tree 12 := .close 25 0x215454734273217371434372734274327132324074a994a7738597a497537453425395437532435140519531215095305310
private theorem box23860_8_gram12_checked : box23860_8_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram12_run (by decide +kernel)

def box23860_8_gram10 : Tree 12 := .split 29 0x73857532738575327385753273857532324073854253753291b0b96094603240738542536052753264b065403240431042534351405154b1b051 0 5 (174516966450917) box23860_8_gram11 box23860_8_gram12
private theorem box23860_8_gram10_checked : box23860_8_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram10_run box23860_8_gram10_left_eq box23860_8_gram10_right_eq box23860_8_gram11_checked box23860_8_gram12_checked

private def box23860_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram9_right.bind (run row23860Orientation.signs 24 0x7385753273857532738575327385213075329460324095b67385425364b0b96032404253605243514051654054b1b051))).map Grid.toRows)
private def box23860_8_gram13_run0 : Option (Grid 12) := box23860_8_gram13_run0Rows.map Grid.ofRows
private theorem box23860_8_gram13_run0_eq : (box23860_8_gram9_right.bind (run row23860Orientation.signs 24 0x7385753273857532738575327385213075329460324095b67385425364b0b96032404253605243514051654054b1b051)) = box23860_8_gram13_run0 := by decide +kernel

private theorem box23860_8_gram13_run : box23860_8_gram9_right.bind (run row23860Orientation.signs 24 0x7385753273857532738575327385213075329460324095b67385425364b0b96032404253605243514051654054b1b051) = box23860_8_gram13_run0 :=
  box23860_8_gram13_run0_eq

private def box23860_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram13_run0 0 0 0 5 (174516966450917) false).map Grid.toRows)
private def box23860_8_gram13_left : Option (Grid 12) := box23860_8_gram13_leftRows.map Grid.ofRows
private theorem box23860_8_gram13_left_eq : splitChild? row23860Orientation.signs box23860_8_gram13_run0 0 0 0 5 (174516966450917) false = box23860_8_gram13_left := by decide +kernel

private def box23860_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram13_run0 0 0 0 5 (174516966450917) true).map Grid.toRows)
private def box23860_8_gram13_right : Option (Grid 12) := box23860_8_gram13_rightRows.map Grid.ofRows
private theorem box23860_8_gram13_right_eq : splitChild? row23860Orientation.signs box23860_8_gram13_run0 0 0 0 5 (174516966450917) true = box23860_8_gram13_right := by decide +kernel

private def box23860_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram13_left.bind (run row23860Orientation.signs 32 0x8097908780967096987597a49853975374537532703286b185b1762194b061b0b960956095406540614021307120321074a994a776b5738597a4975374538153715370536052b7327532b3514351b251b05140513250215095305310))).map Grid.toRows)
private def box23860_8_gram14_run0 : Option (Grid 12) := box23860_8_gram14_run0Rows.map Grid.ofRows
private theorem box23860_8_gram14_run0_eq : (box23860_8_gram13_left.bind (run row23860Orientation.signs 32 0x8097908780967096987597a49853975374537532703286b185b1762194b061b0b960956095406540614021307120321074a994a776b5738597a4975374538153715370536052b7327532b3514351b251b05140513250215095305310)) = box23860_8_gram14_run0 := by decide +kernel

private def box23860_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram14_run0.bind (run row23860Orientation.signs 14 0x8097908780967096987597a49853975374537532703286b185b17621))).map Grid.toRows)
private def box23860_8_gram14_run32 : Option (Grid 12) := box23860_8_gram14_run32Rows.map Grid.ofRows
private theorem box23860_8_gram14_run32_eq : (box23860_8_gram14_run0.bind (run row23860Orientation.signs 14 0x8097908780967096987597a49853975374537532703286b185b17621)) = box23860_8_gram14_run32 := by decide +kernel

private theorem box23860_8_gram14_run : box23860_8_gram13_left.bind (run row23860Orientation.signs 46 0x8097908780967096987597a49853975374537532703286b185b1762194b061b0b960956095406540614021307120321074a994a776b5738597a4975374538153715370536052b7327532b3514351b251b05140513250215095305310) = box23860_8_gram14_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x8097908780967096987597a49853975374537532703286b185b1762194b061b0b960956095406540614021307120321074a994a776b5738597a4975374538153715370536052b7327532b3514351b251b05140513250215095305310 box23860_8_gram14_run0_eq (box23860_8_gram14_run32_eq)

def box23860_8_gram14 : Tree 12 := .close 46 0x8097908780967096987597a49853975374537532703286b185b1762194b061b0b960956095406540614021307120321074a994a776b5738597a4975374538153715370536052b7327532b3514351b251b05140513250215095305310
private theorem box23860_8_gram14_checked : box23860_8_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram14_run (by decide +kernel)

private def box23860_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram13_right.bind (run row23860Orientation.signs 18 0x5397958797a498b394b0b96074a994a797a49753745395437532b3514351b05195305310))).map Grid.toRows)
private def box23860_8_gram15_run0 : Option (Grid 12) := box23860_8_gram15_run0Rows.map Grid.ofRows
private theorem box23860_8_gram15_run0_eq : (box23860_8_gram13_right.bind (run row23860Orientation.signs 18 0x5397958797a498b394b0b96074a994a797a49753745395437532b3514351b05195305310)) = box23860_8_gram15_run0 := by decide +kernel

private theorem box23860_8_gram15_run : box23860_8_gram13_right.bind (run row23860Orientation.signs 18 0x5397958797a498b394b0b96074a994a797a49753745395437532b3514351b05195305310) = box23860_8_gram15_run0 :=
  box23860_8_gram15_run0_eq

def box23860_8_gram15 : Tree 12 := .close 18 0x5397958797a498b394b0b96074a994a797a49753745395437532b3514351b05195305310
private theorem box23860_8_gram15_checked : box23860_8_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram15_run (by decide +kernel)

def box23860_8_gram13 : Tree 12 := .split 24 0x7385753273857532738575327385213075329460324095b67385425364b0b96032404253605243514051654054b1b051 0 5 (174516966450917) box23860_8_gram14 box23860_8_gram15
private theorem box23860_8_gram13_checked : box23860_8_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram13_run box23860_8_gram13_left_eq box23860_8_gram13_right_eq box23860_8_gram14_checked box23860_8_gram15_checked

def box23860_8_gram9 : Tree 12 := .split 1 0x5310 1 11 (76512878925347) box23860_8_gram10 box23860_8_gram13
private theorem box23860_8_gram9_checked : box23860_8_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram9_run box23860_8_gram9_left_eq box23860_8_gram9_right_eq box23860_8_gram10_checked box23860_8_gram13_checked

private def box23860_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_8_gram16_run0 : Option (Grid 12) := box23860_8_gram16_run0Rows.map Grid.ofRows
private theorem box23860_8_gram16_run0_eq : (box23860_8_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_8_gram16_run0 := by decide +kernel

private theorem box23860_8_gram16_run : box23860_8_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_8_gram16_run0 :=
  box23860_8_gram16_run0_eq

private def box23860_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram16_run0 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box23860_8_gram16_left : Option (Grid 12) := box23860_8_gram16_leftRows.map Grid.ofRows
private theorem box23860_8_gram16_left_eq : splitChild? row23860Orientation.signs box23860_8_gram16_run0 0 0 1 11 (76512878925347) false = box23860_8_gram16_left := by decide +kernel

private def box23860_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram16_run0 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box23860_8_gram16_right : Option (Grid 12) := box23860_8_gram16_rightRows.map Grid.ofRows
private theorem box23860_8_gram16_right_eq : splitChild? row23860Orientation.signs box23860_8_gram16_run0 0 0 1 11 (76512878925347) true = box23860_8_gram16_right := by decide +kernel

private def box23860_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram16_left.bind (run row23860Orientation.signs 20 0x7385654363427532738542537532324073854253753294b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_8_gram17_run0 : Option (Grid 12) := box23860_8_gram17_run0Rows.map Grid.ofRows
private theorem box23860_8_gram17_run0_eq : (box23860_8_gram16_left.bind (run row23860Orientation.signs 20 0x7385654363427532738542537532324073854253753294b0324042534351405191b0b96054b1b051)) = box23860_8_gram17_run0 := by decide +kernel

private theorem box23860_8_gram17_run : box23860_8_gram16_left.bind (run row23860Orientation.signs 20 0x7385654363427532738542537532324073854253753294b0324042534351405191b0b96054b1b051) = box23860_8_gram17_run0 :=
  box23860_8_gram17_run0_eq

private def box23860_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram17_run0 0 0 0 5 (195139218630113) false).map Grid.toRows)
private def box23860_8_gram17_left : Option (Grid 12) := box23860_8_gram17_leftRows.map Grid.ofRows
private theorem box23860_8_gram17_left_eq : splitChild? row23860Orientation.signs box23860_8_gram17_run0 0 0 0 5 (195139218630113) false = box23860_8_gram17_left := by decide +kernel

private def box23860_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram17_run0 0 0 0 5 (195139218630113) true).map Grid.toRows)
private def box23860_8_gram17_right : Option (Grid 12) := box23860_8_gram17_rightRows.map Grid.ofRows
private theorem box23860_8_gram17_right_eq : splitChild? row23860Orientation.signs box23860_8_gram17_run0 0 0 0 5 (195139218630113) true = box23860_8_gram17_right := by decide +kernel

private def box23860_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram17_left.bind (run row23860Orientation.signs 30 0x71537143437273427132324074a994a7738597a49753425395437532743294b0b96032407385945342539043605275324351b0514051953121505310))).map Grid.toRows)
private def box23860_8_gram18_run0 : Option (Grid 12) := box23860_8_gram18_run0Rows.map Grid.ofRows
private theorem box23860_8_gram18_run0_eq : (box23860_8_gram17_left.bind (run row23860Orientation.signs 30 0x71537143437273427132324074a994a7738597a49753425395437532743294b0b96032407385945342539043605275324351b0514051953121505310)) = box23860_8_gram18_run0 := by decide +kernel

private theorem box23860_8_gram18_run : box23860_8_gram17_left.bind (run row23860Orientation.signs 30 0x71537143437273427132324074a994a7738597a49753425395437532743294b0b96032407385945342539043605275324351b0514051953121505310) = box23860_8_gram18_run0 :=
  box23860_8_gram18_run0_eq

def box23860_8_gram18 : Tree 12 := .close 30 0x71537143437273427132324074a994a7738597a49753425395437532743294b0b96032407385945342539043605275324351b0514051953121505310
private theorem box23860_8_gram18_checked : box23860_8_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram18_run (by decide +kernel)

private def box23860_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram17_right.bind (run row23860Orientation.signs 23 0x74a994a797a497539543743294b0b960324074a9738597a497539453425395439043753274324351b05195305310))).map Grid.toRows)
private def box23860_8_gram19_run0 : Option (Grid 12) := box23860_8_gram19_run0Rows.map Grid.ofRows
private theorem box23860_8_gram19_run0_eq : (box23860_8_gram17_right.bind (run row23860Orientation.signs 23 0x74a994a797a497539543743294b0b960324074a9738597a497539453425395439043753274324351b05195305310)) = box23860_8_gram19_run0 := by decide +kernel

private theorem box23860_8_gram19_run : box23860_8_gram17_right.bind (run row23860Orientation.signs 23 0x74a994a797a497539543743294b0b960324074a9738597a497539453425395439043753274324351b05195305310) = box23860_8_gram19_run0 :=
  box23860_8_gram19_run0_eq

def box23860_8_gram19 : Tree 12 := .close 23 0x74a994a797a497539543743294b0b960324074a9738597a497539453425395439043753274324351b05195305310
private theorem box23860_8_gram19_checked : box23860_8_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram19_run (by decide +kernel)

def box23860_8_gram17 : Tree 12 := .split 20 0x7385654363427532738542537532324073854253753294b0324042534351405191b0b96054b1b051 0 5 (195139218630113) box23860_8_gram18 box23860_8_gram19
private theorem box23860_8_gram17_checked : box23860_8_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram17_run box23860_8_gram17_left_eq box23860_8_gram17_right_eq box23860_8_gram18_checked box23860_8_gram19_checked

private def box23860_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram16_right.bind (run row23860Orientation.signs 5 0x324042534351405154b1))).map Grid.toRows)
private def box23860_8_gram20_run0 : Option (Grid 12) := box23860_8_gram20_run0Rows.map Grid.ofRows
private theorem box23860_8_gram20_run0_eq : (box23860_8_gram16_right.bind (run row23860Orientation.signs 5 0x324042534351405154b1)) = box23860_8_gram20_run0 := by decide +kernel

private theorem box23860_8_gram20_run : box23860_8_gram16_right.bind (run row23860Orientation.signs 5 0x324042534351405154b1) = box23860_8_gram20_run0 :=
  box23860_8_gram20_run0_eq

private def box23860_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram20_run0 0 0 0 5 (195139218630113) false).map Grid.toRows)
private def box23860_8_gram20_left : Option (Grid 12) := box23860_8_gram20_leftRows.map Grid.ofRows
private theorem box23860_8_gram20_left_eq : splitChild? row23860Orientation.signs box23860_8_gram20_run0 0 0 0 5 (195139218630113) false = box23860_8_gram20_left := by decide +kernel

private def box23860_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram20_run0 0 0 0 5 (195139218630113) true).map Grid.toRows)
private def box23860_8_gram20_right : Option (Grid 12) := box23860_8_gram20_rightRows.map Grid.ofRows
private theorem box23860_8_gram20_right_eq : splitChild? row23860Orientation.signs box23860_8_gram20_run0 0 0 0 5 (195139218630113) true = box23860_8_gram20_right := by decide +kernel

private def box23860_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram20_left.bind (run row23860Orientation.signs 29 0x5397958797a4743274a994a7738597a498b397534253954375327432953194b091b0b96032407385425360527532b3514351b051405165405310))).map Grid.toRows)
private def box23860_8_gram21_run0 : Option (Grid 12) := box23860_8_gram21_run0Rows.map Grid.ofRows
private theorem box23860_8_gram21_run0_eq : (box23860_8_gram20_left.bind (run row23860Orientation.signs 29 0x5397958797a4743274a994a7738597a498b397534253954375327432953194b091b0b96032407385425360527532b3514351b051405165405310)) = box23860_8_gram21_run0 := by decide +kernel

private theorem box23860_8_gram21_run : box23860_8_gram20_left.bind (run row23860Orientation.signs 29 0x5397958797a4743274a994a7738597a498b397534253954375327432953194b091b0b96032407385425360527532b3514351b051405165405310) = box23860_8_gram21_run0 :=
  box23860_8_gram21_run0_eq

def box23860_8_gram21 : Tree 12 := .close 29 0x5397958797a4743274a994a7738597a498b397534253954375327432953194b091b0b96032407385425360527532b3514351b051405165405310
private theorem box23860_8_gram21_checked : box23860_8_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram21_run (by decide +kernel)

private def box23860_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram20_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294b0324074a994a7738597a4975342539543904375327432953194b091b0b9603240738542534351b05140515310))).map Grid.toRows)
private def box23860_8_gram22_run0 : Option (Grid 12) := box23860_8_gram22_run0Rows.map Grid.ofRows
private theorem box23860_8_gram22_run0_eq : (box23860_8_gram20_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294b0324074a994a7738597a4975342539543904375327432953194b091b0b9603240738542534351b05140515310)) = box23860_8_gram22_run0 := by decide +kernel

private theorem box23860_8_gram22_run : box23860_8_gram20_right.bind (run row23860Orientation.signs 30 0x74a994a797a4975395437532743294b0324074a994a7738597a4975342539543904375327432953194b091b0b9603240738542534351b05140515310) = box23860_8_gram22_run0 :=
  box23860_8_gram22_run0_eq

def box23860_8_gram22 : Tree 12 := .close 30 0x74a994a797a4975395437532743294b0324074a994a7738597a4975342539543904375327432953194b091b0b9603240738542534351b05140515310
private theorem box23860_8_gram22_checked : box23860_8_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram22_run (by decide +kernel)

def box23860_8_gram20 : Tree 12 := .split 5 0x324042534351405154b1 0 5 (195139218630113) box23860_8_gram21 box23860_8_gram22
private theorem box23860_8_gram20_checked : box23860_8_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram20_run box23860_8_gram20_left_eq box23860_8_gram20_right_eq box23860_8_gram21_checked box23860_8_gram22_checked

def box23860_8_gram16 : Tree 12 := .split 2 0x95305310 1 11 (76512878925347) box23860_8_gram17 box23860_8_gram20
private theorem box23860_8_gram16_checked : box23860_8_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram16_run box23860_8_gram16_left_eq box23860_8_gram16_right_eq box23860_8_gram17_checked box23860_8_gram20_checked

def box23860_8_gram8 : Tree 12 := .split 3 0x4321425354b1 0 5 (184828092540515) box23860_8_gram9 box23860_8_gram16
private theorem box23860_8_gram8_checked : box23860_8_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram8_run box23860_8_gram8_left_eq box23860_8_gram8_right_eq box23860_8_gram9_checked box23860_8_gram16_checked

private def box23860_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_8_gram23_run0 : Option (Grid 12) := box23860_8_gram23_run0Rows.map Grid.ofRows
private theorem box23860_8_gram23_run0_eq : (box23860_8_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_8_gram23_run0 := by decide +kernel

private theorem box23860_8_gram23_run : box23860_8_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_8_gram23_run0 :=
  box23860_8_gram23_run0_eq

private def box23860_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram23_run0 0 0 0 5 (184828092540515) false).map Grid.toRows)
private def box23860_8_gram23_left : Option (Grid 12) := box23860_8_gram23_leftRows.map Grid.ofRows
private theorem box23860_8_gram23_left_eq : splitChild? row23860Orientation.signs box23860_8_gram23_run0 0 0 0 5 (184828092540515) false = box23860_8_gram23_left := by decide +kernel

private def box23860_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram23_run0 0 0 0 5 (184828092540515) true).map Grid.toRows)
private def box23860_8_gram23_right : Option (Grid 12) := box23860_8_gram23_rightRows.map Grid.ofRows
private theorem box23860_8_gram23_right_eq : splitChild? row23860Orientation.signs box23860_8_gram23_run0 0 0 0 5 (184828092540515) true = box23860_8_gram23_right := by decide +kernel

private def box23860_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram23_left.bind (run row23860Orientation.signs 16 0x7385213032102153753232107385753221303210738560524051215065405310))).map Grid.toRows)
private def box23860_8_gram24_run0 : Option (Grid 12) := box23860_8_gram24_run0Rows.map Grid.ofRows
private theorem box23860_8_gram24_run0_eq : (box23860_8_gram23_left.bind (run row23860Orientation.signs 16 0x7385213032102153753232107385753221303210738560524051215065405310)) = box23860_8_gram24_run0 := by decide +kernel

private theorem box23860_8_gram24_run : box23860_8_gram23_left.bind (run row23860Orientation.signs 16 0x7385213032102153753232107385753221303210738560524051215065405310) = box23860_8_gram24_run0 :=
  box23860_8_gram24_run0_eq

private def box23860_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram24_run0 0 0 1 11 (99956054524322) false).map Grid.toRows)
private def box23860_8_gram24_left : Option (Grid 12) := box23860_8_gram24_leftRows.map Grid.ofRows
private theorem box23860_8_gram24_left_eq : splitChild? row23860Orientation.signs box23860_8_gram24_run0 0 0 1 11 (99956054524322) false = box23860_8_gram24_left := by decide +kernel

private def box23860_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram24_run0 0 0 1 11 (99956054524322) true).map Grid.toRows)
private def box23860_8_gram24_right : Option (Grid 12) := box23860_8_gram24_rightRows.map Grid.ofRows
private theorem box23860_8_gram24_right_eq : splitChild? row23860Orientation.signs box23860_8_gram24_run0 0 0 1 11 (99956054524322) true = box23860_8_gram24_right := by decide +kernel

private def box23860_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram24_left.bind (run row23860Orientation.signs 32 0x20744273425343727342704274a994a797a4975375329460954074a994a7738597a49753753264b094609540742095b6738542537053753243514051954194b064b091b0b9607385753254b1b0513210))).map Grid.toRows)
private def box23860_8_gram25_run0 : Option (Grid 12) := box23860_8_gram25_run0Rows.map Grid.ofRows
private theorem box23860_8_gram25_run0_eq : (box23860_8_gram24_left.bind (run row23860Orientation.signs 32 0x20744273425343727342704274a994a797a4975375329460954074a994a7738597a49753753264b094609540742095b6738542537053753243514051954194b064b091b0b9607385753254b1b0513210)) = box23860_8_gram25_run0 := by decide +kernel

private def box23860_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram25_run0.bind (run row23860Orientation.signs 8 0x20744273425343727342704274a994a7))).map Grid.toRows)
private def box23860_8_gram25_run32 : Option (Grid 12) := box23860_8_gram25_run32Rows.map Grid.ofRows
private theorem box23860_8_gram25_run32_eq : (box23860_8_gram25_run0.bind (run row23860Orientation.signs 8 0x20744273425343727342704274a994a7)) = box23860_8_gram25_run32 := by decide +kernel

private theorem box23860_8_gram25_run : box23860_8_gram24_left.bind (run row23860Orientation.signs 40 0x20744273425343727342704274a994a797a4975375329460954074a994a7738597a49753753264b094609540742095b6738542537053753243514051954194b064b091b0b9607385753254b1b0513210) = box23860_8_gram25_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x20744273425343727342704274a994a797a4975375329460954074a994a7738597a49753753264b094609540742095b6738542537053753243514051954194b064b091b0b9607385753254b1b0513210 box23860_8_gram25_run0_eq (box23860_8_gram25_run32_eq)

def box23860_8_gram25 : Tree 12 := .close 40 0x20744273425343727342704274a994a797a4975375329460954074a994a7738597a49753753264b094609540742095b6738542537053753243514051954194b064b091b0b9607385753254b1b0513210
private theorem box23860_8_gram25_checked : box23860_8_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram25_run (by decide +kernel)

private def box23860_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram24_right.bind (run row23860Orientation.signs 32 0x5397958773957385987597a49853753294609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210))).map Grid.toRows)
private def box23860_8_gram26_run0 : Option (Grid 12) := box23860_8_gram26_run0Rows.map Grid.ofRows
private theorem box23860_8_gram26_run0_eq : (box23860_8_gram24_right.bind (run row23860Orientation.signs 32 0x5397958773957385987597a49853753294609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210)) = box23860_8_gram26_run0 := by decide +kernel

private def box23860_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram26_run0.bind (run row23860Orientation.signs 12 0x5397958773957385987597a49853753294609540742074a9))).map Grid.toRows)
private def box23860_8_gram26_run32 : Option (Grid 12) := box23860_8_gram26_run32Rows.map Grid.ofRows
private theorem box23860_8_gram26_run32_eq : (box23860_8_gram26_run0.bind (run row23860Orientation.signs 12 0x5397958773957385987597a49853753294609540742074a9)) = box23860_8_gram26_run32 := by decide +kernel

private theorem box23860_8_gram26_run : box23860_8_gram24_right.bind (run row23860Orientation.signs 44 0x5397958773957385987597a49853753294609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210) = box23860_8_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x5397958773957385987597a49853753294609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210 box23860_8_gram26_run0_eq (box23860_8_gram26_run32_eq)

def box23860_8_gram26 : Tree 12 := .close 44 0x5397958773957385987597a49853753294609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b0513210
private theorem box23860_8_gram26_checked : box23860_8_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram26_run (by decide +kernel)

def box23860_8_gram24 : Tree 12 := .split 16 0x7385213032102153753232107385753221303210738560524051215065405310 1 11 (99956054524322) box23860_8_gram25 box23860_8_gram26
private theorem box23860_8_gram24_checked : box23860_8_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram24_run box23860_8_gram24_left_eq box23860_8_gram24_right_eq box23860_8_gram25_checked box23860_8_gram26_checked

private def box23860_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram23_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_8_gram27_run0 : Option (Grid 12) := box23860_8_gram27_run0Rows.map Grid.ofRows
private theorem box23860_8_gram27_run0_eq : (box23860_8_gram23_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_8_gram27_run0 := by decide +kernel

private theorem box23860_8_gram27_run : box23860_8_gram23_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_8_gram27_run0 :=
  box23860_8_gram27_run0_eq

private def box23860_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram27_run0 0 0 1 11 (99956054524322) false).map Grid.toRows)
private def box23860_8_gram27_left : Option (Grid 12) := box23860_8_gram27_leftRows.map Grid.ofRows
private theorem box23860_8_gram27_left_eq : splitChild? row23860Orientation.signs box23860_8_gram27_run0 0 0 1 11 (99956054524322) false = box23860_8_gram27_left := by decide +kernel

private def box23860_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram27_run0 0 0 1 11 (99956054524322) true).map Grid.toRows)
private def box23860_8_gram27_right : Option (Grid 12) := box23860_8_gram27_rightRows.map Grid.ofRows
private theorem box23860_8_gram27_right_eq : splitChild? row23860Orientation.signs box23860_8_gram27_run0 0 0 1 11 (99956054524322) true = box23860_8_gram27_right := by decide +kernel

private def box23860_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram27_left.bind (run row23860Orientation.signs 5 0x324042534351405154b1))).map Grid.toRows)
private def box23860_8_gram28_run0 : Option (Grid 12) := box23860_8_gram28_run0Rows.map Grid.ofRows
private theorem box23860_8_gram28_run0_eq : (box23860_8_gram27_left.bind (run row23860Orientation.signs 5 0x324042534351405154b1)) = box23860_8_gram28_run0 := by decide +kernel

private theorem box23860_8_gram28_run : box23860_8_gram27_left.bind (run row23860Orientation.signs 5 0x324042534351405154b1) = box23860_8_gram28_run0 :=
  box23860_8_gram28_run0_eq

private def box23860_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram28_run0 0 0 0 5 (195139218630113) false).map Grid.toRows)
private def box23860_8_gram28_left : Option (Grid 12) := box23860_8_gram28_leftRows.map Grid.ofRows
private theorem box23860_8_gram28_left_eq : splitChild? row23860Orientation.signs box23860_8_gram28_run0 0 0 0 5 (195139218630113) false = box23860_8_gram28_left := by decide +kernel

private def box23860_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram28_run0 0 0 0 5 (195139218630113) true).map Grid.toRows)
private def box23860_8_gram28_right : Option (Grid 12) := box23860_8_gram28_rightRows.map Grid.ofRows
private theorem box23860_8_gram28_right_eq : splitChild? row23860Orientation.signs box23860_8_gram28_run0 0 0 0 5 (195139218630113) true = box23860_8_gram28_right := by decide +kernel

private def box23860_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram28_left.bind (run row23860Orientation.signs 32 0x5397958797a47453734274a994a7738597a498b3975375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310))).map Grid.toRows)
private def box23860_8_gram29_run0 : Option (Grid 12) := box23860_8_gram29_run0Rows.map Grid.ofRows
private theorem box23860_8_gram29_run0_eq : (box23860_8_gram28_left.bind (run row23860Orientation.signs 32 0x5397958797a47453734274a994a7738597a498b3975375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310)) = box23860_8_gram29_run0 := by decide +kernel

private def box23860_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram29_run0.bind (run row23860Orientation.signs 2 0x53979587))).map Grid.toRows)
private def box23860_8_gram29_run32 : Option (Grid 12) := box23860_8_gram29_run32Rows.map Grid.ofRows
private theorem box23860_8_gram29_run32_eq : (box23860_8_gram29_run0.bind (run row23860Orientation.signs 2 0x53979587)) = box23860_8_gram29_run32 := by decide +kernel

private theorem box23860_8_gram29_run : box23860_8_gram28_left.bind (run row23860Orientation.signs 34 0x5397958797a47453734274a994a7738597a498b3975375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310) = box23860_8_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x5397958797a47453734274a994a7738597a498b3975375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310 box23860_8_gram29_run0_eq (box23860_8_gram29_run32_eq)

def box23860_8_gram29 : Tree 12 := .close 34 0x5397958797a47453734274a994a7738597a498b3975375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310
private theorem box23860_8_gram29_checked : box23860_8_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram29_run (by decide +kernel)

private def box23860_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram28_right.bind (run row23860Orientation.signs 28 0x74a994a79785987597a47532743274a994a79785738597a498b3954375327432953194b091b0b96032404253b3514351b051405195305310))).map Grid.toRows)
private def box23860_8_gram30_run0 : Option (Grid 12) := box23860_8_gram30_run0Rows.map Grid.ofRows
private theorem box23860_8_gram30_run0_eq : (box23860_8_gram28_right.bind (run row23860Orientation.signs 28 0x74a994a79785987597a47532743274a994a79785738597a498b3954375327432953194b091b0b96032404253b3514351b051405195305310)) = box23860_8_gram30_run0 := by decide +kernel

private theorem box23860_8_gram30_run : box23860_8_gram28_right.bind (run row23860Orientation.signs 28 0x74a994a79785987597a47532743274a994a79785738597a498b3954375327432953194b091b0b96032404253b3514351b051405195305310) = box23860_8_gram30_run0 :=
  box23860_8_gram30_run0_eq

def box23860_8_gram30 : Tree 12 := .close 28 0x74a994a79785987597a47532743274a994a79785738597a498b3954375327432953194b091b0b96032404253b3514351b051405195305310
private theorem box23860_8_gram30_checked : box23860_8_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram30_run (by decide +kernel)

def box23860_8_gram28 : Tree 12 := .split 5 0x324042534351405154b1 0 5 (195139218630113) box23860_8_gram29 box23860_8_gram30
private theorem box23860_8_gram28_checked : box23860_8_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram28_run box23860_8_gram28_left_eq box23860_8_gram28_right_eq box23860_8_gram29_checked box23860_8_gram30_checked

private def box23860_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram27_right.bind (run row23860Orientation.signs 12 0x3240738542537532324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_8_gram31_run0 : Option (Grid 12) := box23860_8_gram31_run0Rows.map Grid.ofRows
private theorem box23860_8_gram31_run0_eq : (box23860_8_gram27_right.bind (run row23860Orientation.signs 12 0x3240738542537532324042534351405191b0b96054b1b051)) = box23860_8_gram31_run0 := by decide +kernel

private theorem box23860_8_gram31_run : box23860_8_gram27_right.bind (run row23860Orientation.signs 12 0x3240738542537532324042534351405191b0b96054b1b051) = box23860_8_gram31_run0 :=
  box23860_8_gram31_run0_eq

private def box23860_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram31_run0 0 0 0 5 (195139218630113) false).map Grid.toRows)
private def box23860_8_gram31_left : Option (Grid 12) := box23860_8_gram31_leftRows.map Grid.ofRows
private theorem box23860_8_gram31_left_eq : splitChild? row23860Orientation.signs box23860_8_gram31_run0 0 0 0 5 (195139218630113) false = box23860_8_gram31_left := by decide +kernel

private def box23860_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram31_run0 0 0 0 5 (195139218630113) true).map Grid.toRows)
private def box23860_8_gram31_right : Option (Grid 12) := box23860_8_gram31_rightRows.map Grid.ofRows
private theorem box23860_8_gram31_right_eq : splitChild? row23860Orientation.signs box23860_8_gram31_run0 0 0 0 5 (195139218630113) true = box23860_8_gram31_right := by decide +kernel

private def box23860_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram31_left.bind (run row23860Orientation.signs 30 0x94a797a4975374537532954174a994a7738597a4975374537532954194b091b0b96032107385605275324351b0514051953132502150654095305310))).map Grid.toRows)
private def box23860_8_gram32_run0 : Option (Grid 12) := box23860_8_gram32_run0Rows.map Grid.ofRows
private theorem box23860_8_gram32_run0_eq : (box23860_8_gram31_left.bind (run row23860Orientation.signs 30 0x94a797a4975374537532954174a994a7738597a4975374537532954194b091b0b96032107385605275324351b0514051953132502150654095305310)) = box23860_8_gram32_run0 := by decide +kernel

private theorem box23860_8_gram32_run : box23860_8_gram31_left.bind (run row23860Orientation.signs 30 0x94a797a4975374537532954174a994a7738597a4975374537532954194b091b0b96032107385605275324351b0514051953132502150654095305310) = box23860_8_gram32_run0 :=
  box23860_8_gram32_run0_eq

def box23860_8_gram32 : Tree 12 := .close 30 0x94a797a4975374537532954174a994a7738597a4975374537532954194b091b0b96032107385605275324351b0514051953132502150654095305310
private theorem box23860_8_gram32_checked : box23860_8_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram32_run (by decide +kernel)

private def box23860_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram31_right.bind (run row23860Orientation.signs 32 0x74a994a79785987597a4745373427532954174a994a79785738597a498b37453425375329541953194b091b0b9603210738521537532b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_8_gram33_run0 : Option (Grid 12) := box23860_8_gram33_run0Rows.map Grid.ofRows
private theorem box23860_8_gram33_run0_eq : (box23860_8_gram31_right.bind (run row23860Orientation.signs 32 0x74a994a79785987597a4745373427532954174a994a79785738597a498b37453425375329541953194b091b0b9603210738521537532b3514351b0514051215095305310)) = box23860_8_gram33_run0 := by decide +kernel

private def box23860_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram33_run0.bind (run row23860Orientation.signs 2 0x74a994a7))).map Grid.toRows)
private def box23860_8_gram33_run32 : Option (Grid 12) := box23860_8_gram33_run32Rows.map Grid.ofRows
private theorem box23860_8_gram33_run32_eq : (box23860_8_gram33_run0.bind (run row23860Orientation.signs 2 0x74a994a7)) = box23860_8_gram33_run32 := by decide +kernel

private theorem box23860_8_gram33_run : box23860_8_gram31_right.bind (run row23860Orientation.signs 34 0x74a994a79785987597a4745373427532954174a994a79785738597a498b37453425375329541953194b091b0b9603210738521537532b3514351b0514051215095305310) = box23860_8_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x74a994a79785987597a4745373427532954174a994a79785738597a498b37453425375329541953194b091b0b9603210738521537532b3514351b0514051215095305310 box23860_8_gram33_run0_eq (box23860_8_gram33_run32_eq)

def box23860_8_gram33 : Tree 12 := .close 34 0x74a994a79785987597a4745373427532954174a994a79785738597a498b37453425375329541953194b091b0b9603210738521537532b3514351b0514051215095305310
private theorem box23860_8_gram33_checked : box23860_8_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram33_run (by decide +kernel)

def box23860_8_gram31 : Tree 12 := .split 12 0x3240738542537532324042534351405191b0b96054b1b051 0 5 (195139218630113) box23860_8_gram32 box23860_8_gram33
private theorem box23860_8_gram31_checked : box23860_8_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram31_run box23860_8_gram31_left_eq box23860_8_gram31_right_eq box23860_8_gram32_checked box23860_8_gram33_checked

def box23860_8_gram27 : Tree 12 := .split 1 0x5310 1 11 (99956054524322) box23860_8_gram28 box23860_8_gram31
private theorem box23860_8_gram27_checked : box23860_8_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram27_run box23860_8_gram27_left_eq box23860_8_gram27_right_eq box23860_8_gram28_checked box23860_8_gram31_checked

def box23860_8_gram23 : Tree 12 := .split 1 0x54b1 0 5 (184828092540515) box23860_8_gram24 box23860_8_gram27
private theorem box23860_8_gram23_checked : box23860_8_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram23_run box23860_8_gram23_left_eq box23860_8_gram23_right_eq box23860_8_gram24_checked box23860_8_gram27_checked

def box23860_8_gram7 : Tree 12 := .split 1 0x4251 1 11 (88234466724835) box23860_8_gram8 box23860_8_gram23
private theorem box23860_8_gram7_checked : box23860_8_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram7_run box23860_8_gram7_left_eq box23860_8_gram7_right_eq box23860_8_gram8_checked box23860_8_gram23_checked

def box23860_8_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (164205840361319) box23860_8_gram6 box23860_8_gram7
theorem box23860_8_gram5_checked : box23860_8_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram5_run box23860_8_gram5_left_eq box23860_8_gram5_right_eq box23860_8_gram6_checked box23860_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
