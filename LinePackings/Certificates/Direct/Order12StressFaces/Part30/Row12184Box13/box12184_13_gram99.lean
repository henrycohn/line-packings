module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram83_right.bind (run row12184Orientation.signs 6 0x6052652060526520a0756075))).map Grid.toRows)
private def box12184_13_gram99_run0 : Option (Grid 12) := box12184_13_gram99_run0Rows.map Grid.ofRows
private theorem box12184_13_gram99_run0_eq : (box12184_13_gram83_right.bind (run row12184Orientation.signs 6 0x6052652060526520a0756075)) = box12184_13_gram99_run0 := by decide +kernel

private theorem box12184_13_gram99_run : box12184_13_gram83_right.bind (run row12184Orientation.signs 6 0x6052652060526520a0756075) = box12184_13_gram99_run0 :=
  box12184_13_gram99_run0_eq

private def box12184_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram99_run0 0 0 0 7 (141016684780464) false).map Grid.toRows)
private def box12184_13_gram99_left : Option (Grid 12) := box12184_13_gram99_leftRows.map Grid.ofRows
private theorem box12184_13_gram99_left_eq : splitChild? row12184Orientation.signs box12184_13_gram99_run0 0 0 0 7 (141016684780464) false = box12184_13_gram99_left := by decide +kernel

private def box12184_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram99_run0 0 0 0 7 (141016684780464) true).map Grid.toRows)
private def box12184_13_gram99_right : Option (Grid 12) := box12184_13_gram99_rightRows.map Grid.ofRows
private theorem box12184_13_gram99_right_eq : splitChild? row12184Orientation.signs box12184_13_gram99_run0 0 0 0 7 (141016684780464) true = box12184_13_gram99_right := by decide +kernel

private def box12184_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram99_left.bind (run row12184Orientation.signs 7 0x5176b0a5b075a052617051707130))).map Grid.toRows)
private def box12184_13_gram100_run0 : Option (Grid 12) := box12184_13_gram100_run0Rows.map Grid.ofRows
private theorem box12184_13_gram100_run0_eq : (box12184_13_gram99_left.bind (run row12184Orientation.signs 7 0x5176b0a5b075a052617051707130)) = box12184_13_gram100_run0 := by decide +kernel

private theorem box12184_13_gram100_run : box12184_13_gram99_left.bind (run row12184Orientation.signs 7 0x5176b0a5b075a052617051707130) = box12184_13_gram100_run0 :=
  box12184_13_gram100_run0_eq

private def box12184_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram100_run0 0 0 0 5 (197630129977245) false).map Grid.toRows)
private def box12184_13_gram100_left : Option (Grid 12) := box12184_13_gram100_leftRows.map Grid.ofRows
private theorem box12184_13_gram100_left_eq : splitChild? row12184Orientation.signs box12184_13_gram100_run0 0 0 0 5 (197630129977245) false = box12184_13_gram100_left := by decide +kernel

private def box12184_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram100_run0 0 0 0 5 (197630129977245) true).map Grid.toRows)
private def box12184_13_gram100_right : Option (Grid 12) := box12184_13_gram100_rightRows.map Grid.ofRows
private theorem box12184_13_gram100_right_eq : splitChild? row12184Orientation.signs box12184_13_gram100_run0 0 0 0 5 (197630129977245) true = box12184_13_gram100_right := by decide +kernel

private def box12184_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram100_left.bind (run row12184Orientation.signs 32 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052a250652086b9b986b1a2a052605286b02170a250a130652072ba86b9b9a7b6a7a675a0526052a2506520b176a6b5b2a5b0a5b075a075a0526052a25065205310))).map Grid.toRows)
private def box12184_13_gram101_run0 : Option (Grid 12) := box12184_13_gram101_run0Rows.map Grid.ofRows
private theorem box12184_13_gram101_run0_eq : (box12184_13_gram100_left.bind (run row12184Orientation.signs 32 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052a250652086b9b986b1a2a052605286b02170a250a130652072ba86b9b9a7b6a7a675a0526052a2506520b176a6b5b2a5b0a5b075a075a0526052a25065205310)) = box12184_13_gram101_run0 := by decide +kernel

private def box12184_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram101_run0.bind (run row12184Orientation.signs 19 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052))).map Grid.toRows)
private def box12184_13_gram101_run32 : Option (Grid 12) := box12184_13_gram101_run32Rows.map Grid.ofRows
private theorem box12184_13_gram101_run32_eq : (box12184_13_gram101_run0.bind (run row12184Orientation.signs 19 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052)) = box12184_13_gram101_run32 := by decide +kernel

private theorem box12184_13_gram101_run : box12184_13_gram100_left.bind (run row12184Orientation.signs 51 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052a250652086b9b986b1a2a052605286b02170a250a130652072ba86b9b9a7b6a7a675a0526052a2506520b176a6b5b2a5b0a5b075a075a0526052a25065205310) = box12184_13_gram101_run32 :=
  run_from_eq row12184Orientation.signs 32 19 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052a250652086b9b986b1a2a052605286b02170a250a130652072ba86b9b9a7b6a7a675a0526052a2506520b176a6b5b2a5b0a5b075a075a0526052a25065205310 box12184_13_gram101_run0_eq (box12184_13_gram101_run32_eq)

private def box12184_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram101_run32 0 0 0 7 (130669279384642) false).map Grid.toRows)
private def box12184_13_gram101_left : Option (Grid 12) := box12184_13_gram101_leftRows.map Grid.ofRows
private theorem box12184_13_gram101_left_eq : splitChild? row12184Orientation.signs box12184_13_gram101_run32 0 0 0 7 (130669279384642) false = box12184_13_gram101_left := by decide +kernel

private def box12184_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram101_run32 0 0 0 7 (130669279384642) true).map Grid.toRows)
private def box12184_13_gram101_right : Option (Grid 12) := box12184_13_gram101_rightRows.map Grid.ofRows
private theorem box12184_13_gram101_right_eq : splitChild? row12184Orientation.signs box12184_13_gram101_run32 0 0 0 7 (130669279384642) true = box12184_13_gram101_right := by decide +kernel

private def box12184_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram101_left.bind (run row12184Orientation.signs 32 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a461a46052653264b140a191b0b980b1705310a1b7b6a790b6a6756375b175b07561b4807390626052653264b187b064b0637053703270b1706170517072507130))).map Grid.toRows)
private def box12184_13_gram102_run0 : Option (Grid 12) := box12184_13_gram102_run0Rows.map Grid.ofRows
private theorem box12184_13_gram102_run0_eq : (box12184_13_gram101_left.bind (run row12184Orientation.signs 32 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a461a46052653264b140a191b0b980b1705310a1b7b6a790b6a6756375b175b07561b4807390626052653264b187b064b0637053703270b1706170517072507130)) = box12184_13_gram102_run0 := by decide +kernel

private def box12184_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram102_run0.bind (run row12184Orientation.signs 25 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a4))).map Grid.toRows)
private def box12184_13_gram102_run32 : Option (Grid 12) := box12184_13_gram102_run32Rows.map Grid.ofRows
private theorem box12184_13_gram102_run32_eq : (box12184_13_gram102_run0.bind (run row12184Orientation.signs 25 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a4)) = box12184_13_gram102_run32 := by decide +kernel

private theorem box12184_13_gram102_run : box12184_13_gram101_left.bind (run row12184Orientation.signs 57 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a461a46052653264b140a191b0b980b1705310a1b7b6a790b6a6756375b175b07561b4807390626052653264b187b064b0637053703270b1706170517072507130) = box12184_13_gram102_run32 :=
  run_from_eq row12184Orientation.signs 32 25 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a461a46052653264b140a191b0b980b1705310a1b7b6a790b6a6756375b175b07561b4807390626052653264b187b064b0637053703270b1706170517072507130 box12184_13_gram102_run0_eq (box12184_13_gram102_run32_eq)

def box12184_13_gram102 : Tree 12 := .close 57 0xa194a9b0b98091b690b690b491a461a46052653290b140a1904164b0b98063706170a1b7b6a791b690b640b6a675637591a461a46052653264b140a191b0b980b1705310a1b7b6a790b6a6756375b175b07561b4807390626052653264b187b064b0637053703270b1706170517072507130
private theorem box12184_13_gram102_checked : box12184_13_gram102.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram102_run (by decide +kernel)

private def box12184_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram101_right.bind (run row12184Orientation.signs 32 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b16450a2a052605264b140b1b4a0b980b1706170a250a1306520a1b7b6a790b640b6b0a5a675b175b075a075607561b49062605264b140b16570b170617051707130))).map Grid.toRows)
private def box12184_13_gram103_run0 : Option (Grid 12) := box12184_13_gram103_run0Rows.map Grid.ofRows
private theorem box12184_13_gram103_run0_eq : (box12184_13_gram101_right.bind (run row12184Orientation.signs 32 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b16450a2a052605264b140b1b4a0b980b1706170a250a1306520a1b7b6a790b640b6b0a5a675b175b075a075607561b49062605264b140b16570b170617051707130)) = box12184_13_gram103_run0 := by decide +kernel

private def box12184_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram103_run0.bind (run row12184Orientation.signs 19 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b164))).map Grid.toRows)
private def box12184_13_gram103_run32 : Option (Grid 12) := box12184_13_gram103_run32Rows.map Grid.ofRows
private theorem box12184_13_gram103_run32_eq : (box12184_13_gram103_run0.bind (run row12184Orientation.signs 19 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b164)) = box12184_13_gram103_run32 := by decide +kernel

private theorem box12184_13_gram103_run : box12184_13_gram101_right.bind (run row12184Orientation.signs 51 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b16450a2a052605264b140b1b4a0b980b1706170a250a1306520a1b7b6a790b640b6b0a5a675b175b075a075607561b49062605264b140b16570b170617051707130) = box12184_13_gram103_run32 :=
  run_from_eq row12184Orientation.signs 32 19 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b16450a2a052605264b140b1b4a0b980b1706170a250a1306520a1b7b6a790b640b6b0a5a675b175b075a075607561b49062605264b140b16570b170617051707130 box12184_13_gram103_run0_eq (box12184_13_gram103_run32_eq)

def box12184_13_gram103 : Tree 12 := .close 51 0xb19691a4b16464b1a9b0b4a0b980b1706170a1b7b6a790b640b6b0a5a675b075a07561a4b16450a2a052605264b140b1b4a0b980b1706170a250a1306520a1b7b6a790b640b6b0a5a675b175b075a075607561b49062605264b140b16570b170617051707130
private theorem box12184_13_gram103_checked : box12184_13_gram103.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram103_run (by decide +kernel)

def box12184_13_gram101 : Tree 12 := .split 51 0x92b6b986a05286b0b2a0a25086b9b6a7b0a5a6756375a05260524031a2506520b986a0526052a250652086b9b986b1a2a052605286b02170a250a130652072ba86b9b9a7b6a7a675a0526052a2506520b176a6b5b2a5b0a5b075a075a0526052a25065205310 0 7 (130669279384642) box12184_13_gram102 box12184_13_gram103
private theorem box12184_13_gram101_checked : box12184_13_gram101.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram101_run box12184_13_gram101_left_eq box12184_13_gram101_right_eq box12184_13_gram102_checked box12184_13_gram103_checked

private def box12184_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram100_right.bind (run row12184Orientation.signs 32 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a250a2a052605264b140b1403163702170b36053607260a250a13065205310431040b6b176b0a5b6756375b1756175a0756075a0526052a6b065705170a2505310))).map Grid.toRows)
private def box12184_13_gram104_run0 : Option (Grid 12) := box12184_13_gram104_run0Rows.map Grid.ofRows
private theorem box12184_13_gram104_run0_eq : (box12184_13_gram100_right.bind (run row12184Orientation.signs 32 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a250a2a052605264b140b1403163702170b36053607260a250a13065205310431040b6b176b0a5b6756375b1756175a0756075a0526052a6b065705170a2505310)) = box12184_13_gram104_run0 := by decide +kernel

private def box12184_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram104_run0.bind (run row12184Orientation.signs 26 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a2))).map Grid.toRows)
private def box12184_13_gram104_run32 : Option (Grid 12) := box12184_13_gram104_run32Rows.map Grid.ofRows
private theorem box12184_13_gram104_run32_eq : (box12184_13_gram104_run0.bind (run row12184Orientation.signs 26 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a2)) = box12184_13_gram104_run32 := by decide +kernel

private theorem box12184_13_gram104_run : box12184_13_gram100_right.bind (run row12184Orientation.signs 58 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a250a2a052605264b140b1403163702170b36053607260a250a13065205310431040b6b176b0a5b6756375b1756175a0756075a0526052a6b065705170a2505310) = box12184_13_gram104_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a250a2a052605264b140b1403163702170b36053607260a250a13065205310431040b6b176b0a5b6756375b1756175a0756075a0526052a6b065705170a2505310 box12184_13_gram104_run0_eq (box12184_13_gram104_run32_eq)

def box12184_13_gram104 : Tree 12 := .close 58 0x107670a5a07561a450a2a052605264b1b4a0b170a250a13071306130652070baa3b7b6a740b6b0a5a675b3756375a07561b4b1a250a2a052605264b140b1403163702170b36053607260a250a13065205310431040b6b176b0a5b6756375b1756175a0756075a0526052a6b065705170a2505310
private theorem box12184_13_gram104_checked : box12184_13_gram104.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram104_run (by decide +kernel)

def box12184_13_gram100 : Tree 12 := .split 7 0x5176b0a5b075a052617051707130 0 5 (197630129977245) box12184_13_gram101 box12184_13_gram104
private theorem box12184_13_gram100_checked : box12184_13_gram100.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram100_run box12184_13_gram100_left_eq box12184_13_gram100_right_eq box12184_13_gram101_checked box12184_13_gram104_checked

private def box12184_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram99_right.bind (run row12184Orientation.signs 6 0x605265205076607560526570))).map Grid.toRows)
private def box12184_13_gram105_run0 : Option (Grid 12) := box12184_13_gram105_run0Rows.map Grid.ofRows
private theorem box12184_13_gram105_run0_eq : (box12184_13_gram99_right.bind (run row12184Orientation.signs 6 0x605265205076607560526570)) = box12184_13_gram105_run0 := by decide +kernel

private theorem box12184_13_gram105_run : box12184_13_gram99_right.bind (run row12184Orientation.signs 6 0x605265205076607560526570) = box12184_13_gram105_run0 :=
  box12184_13_gram105_run0_eq

def box12184_13_gram105 : Tree 12 := .close 6 0x605265205076607560526570
private theorem box12184_13_gram105_checked : box12184_13_gram105.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram105_run (by decide +kernel)

def box12184_13_gram99 : Tree 12 := .split 6 0x6052652060526520a0756075 0 7 (141016684780464) box12184_13_gram100 box12184_13_gram105
theorem box12184_13_gram99_checked : box12184_13_gram99.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram99_run box12184_13_gram99_left_eq box12184_13_gram99_right_eq box12184_13_gram100_checked box12184_13_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
