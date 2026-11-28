module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_12_gram161_run : box21995_12_gram160_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram160_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram160_left

private def box21995_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram160_left 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram161_left : Option (Grid 12) := box21995_12_gram161_leftRows.map Grid.ofRows
private theorem box21995_12_gram161_left_eq : splitChild? row21995Orientation.signs box21995_12_gram160_left 0 0 0 5 (181738590257781) false = box21995_12_gram161_left := by decide +kernel

private def box21995_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram160_left 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram161_right : Option (Grid 12) := box21995_12_gram161_rightRows.map Grid.ofRows
private theorem box21995_12_gram161_right_eq : splitChild? row21995Orientation.signs box21995_12_gram160_left 0 0 0 5 (181738590257781) true = box21995_12_gram161_right := by decide +kernel

private def box21995_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram161_left.bind (run row21995Orientation.signs 6 0x703271203210738521505310))).map Grid.toRows)
private def box21995_12_gram162_run0 : Option (Grid 12) := box21995_12_gram162_run0Rows.map Grid.ofRows
private theorem box21995_12_gram162_run0_eq : (box21995_12_gram161_left.bind (run row21995Orientation.signs 6 0x703271203210738521505310)) = box21995_12_gram162_run0 := by decide +kernel

private theorem box21995_12_gram162_run : box21995_12_gram161_left.bind (run row21995Orientation.signs 6 0x703271203210738521505310) = box21995_12_gram162_run0 :=
  box21995_12_gram162_run0_eq

private def box21995_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram162_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram162_left : Option (Grid 12) := box21995_12_gram162_leftRows.map Grid.ofRows
private theorem box21995_12_gram162_left_eq : splitChild? row21995Orientation.signs box21995_12_gram162_run0 0 0 1 11 (106833044371280) false = box21995_12_gram162_left := by decide +kernel

private def box21995_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram162_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram162_right : Option (Grid 12) := box21995_12_gram162_rightRows.map Grid.ofRows
private theorem box21995_12_gram162_right_eq : splitChild? row21995Orientation.signs box21995_12_gram162_run0 0 0 1 11 (106833044371280) true = box21995_12_gram162_right := by decide +kernel

private def box21995_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram162_left.bind (run row21995Orientation.signs 23 0x73857532738575327385753273857532b690738560b27532b6908130738585b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram163_run0 : Option (Grid 12) := box21995_12_gram163_run0Rows.map Grid.ofRows
private theorem box21995_12_gram163_run0_eq : (box21995_12_gram162_left.bind (run row21995Orientation.signs 23 0x73857532738575327385753273857532b690738560b27532b6908130738585b382b380b360b2b690b310b251b051)) = box21995_12_gram163_run0 := by decide +kernel

private theorem box21995_12_gram163_run : box21995_12_gram162_left.bind (run row21995Orientation.signs 23 0x73857532738575327385753273857532b690738560b27532b6908130738585b382b380b360b2b690b310b251b051) = box21995_12_gram163_run0 :=
  box21995_12_gram163_run0_eq

private def box21995_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram163_run0 0 0 0 5 (179053394290695) false).map Grid.toRows)
private def box21995_12_gram163_left : Option (Grid 12) := box21995_12_gram163_leftRows.map Grid.ofRows
private theorem box21995_12_gram163_left_eq : splitChild? row21995Orientation.signs box21995_12_gram163_run0 0 0 0 5 (179053394290695) false = box21995_12_gram163_left := by decide +kernel

private def box21995_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram163_run0 0 0 0 5 (179053394290695) true).map Grid.toRows)
private def box21995_12_gram163_right : Option (Grid 12) := box21995_12_gram163_rightRows.map Grid.ofRows
private theorem box21995_12_gram163_right_eq : splitChild? row21995Orientation.signs box21995_12_gram163_run0 0 0 0 5 (179053394290695) true = box21995_12_gram163_right := by decide +kernel

private def box21995_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram163_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b7627652b73275327132a6b0b690b3103210a187a087738585b390b380b38053a8b265b2a0b260b270527532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram164_run0 : Option (Grid 12) := box21995_12_gram164_run0Rows.map Grid.ofRows
private theorem box21995_12_gram164_run0_eq : (box21995_12_gram163_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b7627652b73275327132a6b0b690b3103210a187a087738585b390b380b38053a8b265b2a0b260b270527532713282b1b351b251b051325021505310)) = box21995_12_gram164_run0 := by decide +kernel

private def box21995_12_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram164_run0.bind (run row21995Orientation.signs 1 0x71ba))).map Grid.toRows)
private def box21995_12_gram164_run32 : Option (Grid 12) := box21995_12_gram164_run32Rows.map Grid.ofRows
private theorem box21995_12_gram164_run32_eq : (box21995_12_gram164_run0.bind (run row21995Orientation.signs 1 0x71ba)) = box21995_12_gram164_run32 := by decide +kernel

private theorem box21995_12_gram164_run : box21995_12_gram163_left.bind (run row21995Orientation.signs 33 0x71baa16461b2b7627652b73275327132a6b0b690b3103210a187a087738585b390b380b38053a8b265b2a0b260b270527532713282b1b351b251b051325021505310) = box21995_12_gram164_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x71baa16461b2b7627652b73275327132a6b0b690b3103210a187a087738585b390b380b38053a8b265b2a0b260b270527532713282b1b351b251b051325021505310 box21995_12_gram164_run0_eq (box21995_12_gram164_run32_eq)

def box21995_12_gram164 : Tree 12 := .close 33 0x71baa16461b2b7627652b73275327132a6b0b690b3103210a187a087738585b390b380b38053a8b265b2a0b260b270527532713282b1b351b251b051325021505310
private theorem box21995_12_gram164_checked : box21995_12_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram163_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram164_run (by decide +kernel)

private def box21995_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram163_right.bind (run row21995Orientation.signs 32 0x71baa187a164a8b261b2b762b73271327621a6b061b0b6907120b3103210a087738585b382b390b38053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram165_run0 : Option (Grid 12) := box21995_12_gram165_run0Rows.map Grid.ofRows
private theorem box21995_12_gram165_run0_eq : (box21995_12_gram163_right.bind (run row21995Orientation.signs 32 0x71baa187a164a8b261b2b762b73271327621a6b061b0b6907120b3103210a087738585b382b390b38053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_12_gram165_run0 := by decide +kernel

private theorem box21995_12_gram165_run : box21995_12_gram163_right.bind (run row21995Orientation.signs 32 0x71baa187a164a8b261b2b762b73271327621a6b061b0b6907120b3103210a087738585b382b390b38053a8b2a0b260b270527532b351b251b051325021505310) = box21995_12_gram165_run0 :=
  box21995_12_gram165_run0_eq

def box21995_12_gram165 : Tree 12 := .close 32 0x71baa187a164a8b261b2b762b73271327621a6b061b0b6907120b3103210a087738585b382b390b38053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_12_gram165_checked : box21995_12_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram163_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram165_run (by decide +kernel)

def box21995_12_gram163 : Tree 12 := .split 23 0x73857532738575327385753273857532b690738560b27532b6908130738585b382b380b360b2b690b310b251b051 0 5 (179053394290695) box21995_12_gram164 box21995_12_gram165
private theorem box21995_12_gram163_checked : box21995_12_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram163_run box21995_12_gram163_left_eq box21995_12_gram163_right_eq box21995_12_gram164_checked box21995_12_gram165_checked

private def box21995_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram162_right.bind (run row21995Orientation.signs 12 0x73857532b690738598b385b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram166_run0 : Option (Grid 12) := box21995_12_gram166_run0Rows.map Grid.ofRows
private theorem box21995_12_gram166_run0_eq : (box21995_12_gram162_right.bind (run row21995Orientation.signs 12 0x73857532b690738598b385b382b360b2b690b310b251b051)) = box21995_12_gram166_run0 := by decide +kernel

private theorem box21995_12_gram166_run : box21995_12_gram162_right.bind (run row21995Orientation.signs 12 0x73857532b690738598b385b382b360b2b690b310b251b051) = box21995_12_gram166_run0 :=
  box21995_12_gram166_run0_eq

private def box21995_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram166_run0 0 0 0 5 (179053394290695) false).map Grid.toRows)
private def box21995_12_gram166_left : Option (Grid 12) := box21995_12_gram166_leftRows.map Grid.ofRows
private theorem box21995_12_gram166_left_eq : splitChild? row21995Orientation.signs box21995_12_gram166_run0 0 0 0 5 (179053394290695) false = box21995_12_gram166_left := by decide +kernel

private def box21995_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram166_run0 0 0 0 5 (179053394290695) true).map Grid.toRows)
private def box21995_12_gram166_right : Option (Grid 12) := box21995_12_gram166_rightRows.map Grid.ofRows
private theorem box21995_12_gram166_right_eq : splitChild? row21995Orientation.signs box21995_12_gram166_run0 0 0 0 5 (179053394290695) true = box21995_12_gram166_right := by decide +kernel

private def box21995_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram166_left.bind (run row21995Orientation.signs 32 0x732171baa1977385a16485b361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram167_run0 : Option (Grid 12) := box21995_12_gram167_run0Rows.map Grid.ofRows
private theorem box21995_12_gram167_run0_eq : (box21995_12_gram166_left.bind (run row21995Orientation.signs 32 0x732171baa1977385a16485b361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_12_gram167_run0 := by decide +kernel

private def box21995_12_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram167_run0.bind (run row21995Orientation.signs 5 0x732171baa1977385a164))).map Grid.toRows)
private def box21995_12_gram167_run32 : Option (Grid 12) := box21995_12_gram167_run32Rows.map Grid.ofRows
private theorem box21995_12_gram167_run32_eq : (box21995_12_gram167_run0.bind (run row21995Orientation.signs 5 0x732171baa1977385a164)) = box21995_12_gram167_run32 := by decide +kernel

private theorem box21995_12_gram167_run : box21995_12_gram166_left.bind (run row21995Orientation.signs 37 0x732171baa1977385a16485b361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_12_gram167_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x732171baa1977385a16485b361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_12_gram167_run0_eq (box21995_12_gram167_run32_eq)

def box21995_12_gram167 : Tree 12 := .close 37 0x732171baa1977385a16485b361b2b7627652b7327532a6b091b0b6907120b310321097b8a087738585b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_12_gram167_checked : box21995_12_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram167_run (by decide +kernel)

private def box21995_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram166_right.bind (run row21995Orientation.signs 30 0x71baa187a16461b2b7627652b7327532a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram168_run0 : Option (Grid 12) := box21995_12_gram168_run0Rows.map Grid.ofRows
private theorem box21995_12_gram168_run0_eq : (box21995_12_gram166_right.bind (run row21995Orientation.signs 30 0x71baa187a16461b2b7627652b7327532a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_12_gram168_run0 := by decide +kernel

private theorem box21995_12_gram168_run : box21995_12_gram166_right.bind (run row21995Orientation.signs 30 0x71baa187a16461b2b7627652b7327532a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_12_gram168_run0 :=
  box21995_12_gram168_run0_eq

def box21995_12_gram168 : Tree 12 := .close 30 0x71baa187a16461b2b7627652b7327532a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_12_gram168_checked : box21995_12_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram168_run (by decide +kernel)

def box21995_12_gram166 : Tree 12 := .split 12 0x73857532b690738598b385b382b360b2b690b310b251b051 0 5 (179053394290695) box21995_12_gram167 box21995_12_gram168
private theorem box21995_12_gram166_checked : box21995_12_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram166_run box21995_12_gram166_left_eq box21995_12_gram166_right_eq box21995_12_gram167_checked box21995_12_gram168_checked

def box21995_12_gram162 : Tree 12 := .split 6 0x703271203210738521505310 1 11 (106833044371280) box21995_12_gram163 box21995_12_gram166
private theorem box21995_12_gram162_checked : box21995_12_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram162_run box21995_12_gram162_left_eq box21995_12_gram162_right_eq box21995_12_gram163_checked box21995_12_gram166_checked

private def box21995_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram161_right.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310))).map Grid.toRows)
private def box21995_12_gram169_run0 : Option (Grid 12) := box21995_12_gram169_run0Rows.map Grid.ofRows
private theorem box21995_12_gram169_run0_eq : (box21995_12_gram161_right.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310)) = box21995_12_gram169_run0 := by decide +kernel

private theorem box21995_12_gram169_run : box21995_12_gram161_right.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310) = box21995_12_gram169_run0 :=
  box21995_12_gram169_run0_eq

private def box21995_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram169_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram169_left : Option (Grid 12) := box21995_12_gram169_leftRows.map Grid.ofRows
private theorem box21995_12_gram169_left_eq : splitChild? row21995Orientation.signs box21995_12_gram169_run0 0 0 1 11 (106833044371280) false = box21995_12_gram169_left := by decide +kernel

private def box21995_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram169_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram169_right : Option (Grid 12) := box21995_12_gram169_rightRows.map Grid.ofRows
private theorem box21995_12_gram169_right_eq : splitChild? row21995Orientation.signs box21995_12_gram169_run0 0 0 1 11 (106833044371280) true = box21995_12_gram169_right := by decide +kernel

private def box21995_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram169_left.bind (run row21995Orientation.signs 28 0x7385753240b1b4607385753273857532b690738565b260b27532b69060b2b690738560b27532b6909083738598b385b382b3b310b251b051))).map Grid.toRows)
private def box21995_12_gram170_run0 : Option (Grid 12) := box21995_12_gram170_run0Rows.map Grid.ofRows
private theorem box21995_12_gram170_run0_eq : (box21995_12_gram169_left.bind (run row21995Orientation.signs 28 0x7385753240b1b4607385753273857532b690738565b260b27532b69060b2b690738560b27532b6909083738598b385b382b3b310b251b051)) = box21995_12_gram170_run0 := by decide +kernel

private theorem box21995_12_gram170_run : box21995_12_gram169_left.bind (run row21995Orientation.signs 28 0x7385753240b1b4607385753273857532b690738565b260b27532b69060b2b690738560b27532b6909083738598b385b382b3b310b251b051) = box21995_12_gram170_run0 :=
  box21995_12_gram170_run0_eq

private def box21995_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram170_run0 0 0 0 5 (184423786224867) false).map Grid.toRows)
private def box21995_12_gram170_left : Option (Grid 12) := box21995_12_gram170_leftRows.map Grid.ofRows
private theorem box21995_12_gram170_left_eq : splitChild? row21995Orientation.signs box21995_12_gram170_run0 0 0 0 5 (184423786224867) false = box21995_12_gram170_left := by decide +kernel

private def box21995_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram170_run0 0 0 0 5 (184423786224867) true).map Grid.toRows)
private def box21995_12_gram170_right : Option (Grid 12) := box21995_12_gram170_rightRows.map Grid.ofRows
private theorem box21995_12_gram170_right_eq : splitChild? row21995Orientation.signs box21995_12_gram170_run0 0 0 0 5 (184423786224867) true = box21995_12_gram170_right := by decide +kernel

private def box21995_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram170_left.bind (run row21995Orientation.signs 25 0x71baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram171_run0 : Option (Grid 12) := box21995_12_gram171_run0Rows.map Grid.ofRows
private theorem box21995_12_gram171_run0_eq : (box21995_12_gram170_left.bind (run row21995Orientation.signs 25 0x71baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_12_gram171_run0 := by decide +kernel

private theorem box21995_12_gram171_run : box21995_12_gram170_left.bind (run row21995Orientation.signs 25 0x71baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_12_gram171_run0 :=
  box21995_12_gram171_run0_eq

def box21995_12_gram171 : Tree 12 := .close 25 0x71baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_12_gram171_checked : box21995_12_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram170_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram171_run (by decide +kernel)

private def box21995_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram170_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b7327491a6b0a1b091b0b6909460b7207120b310321074ba97b8a187a087738598b385b380b390838053a8b2a0b260b2b76276527052b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram172_run0 : Option (Grid 12) := box21995_12_gram172_run0Rows.map Grid.ofRows
private theorem box21995_12_gram172_run0_eq : (box21995_12_gram170_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b7327491a6b0a1b091b0b6909460b7207120b310321074ba97b8a187a087738598b385b380b390838053a8b2a0b260b2b76276527052b7327532713240b1b351b251b051b460325021505310)) = box21995_12_gram172_run0 := by decide +kernel

private def box21995_12_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram172_run0.bind (run row21995Orientation.signs 10 0xb1a771a4a16461b2b7327491a6b0a1b091b0b690))).map Grid.toRows)
private def box21995_12_gram172_run32 : Option (Grid 12) := box21995_12_gram172_run32Rows.map Grid.ofRows
private theorem box21995_12_gram172_run32_eq : (box21995_12_gram172_run0.bind (run row21995Orientation.signs 10 0xb1a771a4a16461b2b7327491a6b0a1b091b0b690)) = box21995_12_gram172_run32 := by decide +kernel

private theorem box21995_12_gram172_run : box21995_12_gram170_right.bind (run row21995Orientation.signs 42 0xb1a771a4a16461b2b7327491a6b0a1b091b0b6909460b7207120b310321074ba97b8a187a087738598b385b380b390838053a8b2a0b260b2b76276527052b7327532713240b1b351b251b051b460325021505310) = box21995_12_gram172_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb1a771a4a16461b2b7327491a6b0a1b091b0b6909460b7207120b310321074ba97b8a187a087738598b385b380b390838053a8b2a0b260b2b76276527052b7327532713240b1b351b251b051b460325021505310 box21995_12_gram172_run0_eq (box21995_12_gram172_run32_eq)

def box21995_12_gram172 : Tree 12 := .close 42 0xb1a771a4a16461b2b7327491a6b0a1b091b0b6909460b7207120b310321074ba97b8a187a087738598b385b380b390838053a8b2a0b260b2b76276527052b7327532713240b1b351b251b051b460325021505310
private theorem box21995_12_gram172_checked : box21995_12_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram170_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram172_run (by decide +kernel)

def box21995_12_gram170 : Tree 12 := .split 28 0x7385753240b1b4607385753273857532b690738565b260b27532b69060b2b690738560b27532b6909083738598b385b382b3b310b251b051 0 5 (184423786224867) box21995_12_gram171 box21995_12_gram172
private theorem box21995_12_gram170_checked : box21995_12_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram169_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram170_run box21995_12_gram170_left_eq box21995_12_gram170_right_eq box21995_12_gram171_checked box21995_12_gram172_checked

private def box21995_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram169_right.bind (run row21995Orientation.signs 10 0xb690738598b385b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram173_run0 : Option (Grid 12) := box21995_12_gram173_run0Rows.map Grid.ofRows
private theorem box21995_12_gram173_run0_eq : (box21995_12_gram169_right.bind (run row21995Orientation.signs 10 0xb690738598b385b382b360b2b690b310b251b051)) = box21995_12_gram173_run0 := by decide +kernel

private theorem box21995_12_gram173_run : box21995_12_gram169_right.bind (run row21995Orientation.signs 10 0xb690738598b385b382b360b2b690b310b251b051) = box21995_12_gram173_run0 :=
  box21995_12_gram173_run0_eq

private def box21995_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram173_run0 0 0 0 5 (184423786224867) false).map Grid.toRows)
private def box21995_12_gram173_left : Option (Grid 12) := box21995_12_gram173_leftRows.map Grid.ofRows
private theorem box21995_12_gram173_left_eq : splitChild? row21995Orientation.signs box21995_12_gram173_run0 0 0 0 5 (184423786224867) false = box21995_12_gram173_left := by decide +kernel

private def box21995_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram173_run0 0 0 0 5 (184423786224867) true).map Grid.toRows)
private def box21995_12_gram173_right : Option (Grid 12) := box21995_12_gram173_rightRows.map Grid.ofRows
private theorem box21995_12_gram173_right_eq : splitChild? row21995Orientation.signs box21995_12_gram173_run0 0 0 0 5 (184423786224867) true = box21995_12_gram173_right := by decide +kernel

private def box21995_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram173_left.bind (run row21995Orientation.signs 28 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram174_run0 : Option (Grid 12) := box21995_12_gram174_run0Rows.map Grid.ofRows
private theorem box21995_12_gram174_run0_eq : (box21995_12_gram173_left.bind (run row21995Orientation.signs 28 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_12_gram174_run0 := by decide +kernel

private theorem box21995_12_gram174_run : box21995_12_gram173_left.bind (run row21995Orientation.signs 28 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_12_gram174_run0 :=
  box21995_12_gram174_run0_eq

def box21995_12_gram174 : Tree 12 := .close 28 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_12_gram174_checked : box21995_12_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram173_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram174_run (by decide +kernel)

private def box21995_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram173_right.bind (run row21995Orientation.signs 27 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram175_run0 : Option (Grid 12) := box21995_12_gram175_run0Rows.map Grid.ofRows
private theorem box21995_12_gram175_run0_eq : (box21995_12_gram173_right.bind (run row21995Orientation.signs 27 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b05121505310)) = box21995_12_gram175_run0 := by decide +kernel

private theorem box21995_12_gram175_run : box21995_12_gram173_right.bind (run row21995Orientation.signs 27 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b05121505310) = box21995_12_gram175_run0 :=
  box21995_12_gram175_run0_eq

def box21995_12_gram175 : Tree 12 := .close 27 0x71baa16461b2b7627652b7327532a6b0b6907120a087738585b380b390838053a8b265b2a0b260b270527532b351b251b05121505310
private theorem box21995_12_gram175_checked : box21995_12_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram175_run (by decide +kernel)

def box21995_12_gram173 : Tree 12 := .split 10 0xb690738598b385b382b360b2b690b310b251b051 0 5 (184423786224867) box21995_12_gram174 box21995_12_gram175
private theorem box21995_12_gram173_checked : box21995_12_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram173_run box21995_12_gram173_left_eq box21995_12_gram173_right_eq box21995_12_gram174_checked box21995_12_gram175_checked

def box21995_12_gram169 : Tree 12 := .split 8 0x70327120321080537032325021505310 1 11 (106833044371280) box21995_12_gram170 box21995_12_gram173
private theorem box21995_12_gram169_checked : box21995_12_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram169_run box21995_12_gram169_left_eq box21995_12_gram169_right_eq box21995_12_gram170_checked box21995_12_gram173_checked

def box21995_12_gram161 : Tree 12 := .split 0 0x0 0 5 (181738590257781) box21995_12_gram162 box21995_12_gram169
theorem box21995_12_gram161_checked : box21995_12_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram160_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram161_run box21995_12_gram161_left_eq box21995_12_gram161_right_eq box21995_12_gram162_checked box21995_12_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
