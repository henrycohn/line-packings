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
private def box12184_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram65_right.bind (run row12184Orientation.signs 8 0x32a0a2505310a0756075a05260525170))).map Grid.toRows)
private def box12184_13_gram75_run0 : Option (Grid 12) := box12184_13_gram75_run0Rows.map Grid.ofRows
private theorem box12184_13_gram75_run0_eq : (box12184_13_gram65_right.bind (run row12184Orientation.signs 8 0x32a0a2505310a0756075a05260525170)) = box12184_13_gram75_run0 := by decide +kernel

private theorem box12184_13_gram75_run : box12184_13_gram65_right.bind (run row12184Orientation.signs 8 0x32a0a2505310a0756075a05260525170) = box12184_13_gram75_run0 :=
  box12184_13_gram75_run0_eq

private def box12184_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram75_run0 0 0 0 7 (186800457873884) false).map Grid.toRows)
private def box12184_13_gram75_left : Option (Grid 12) := box12184_13_gram75_leftRows.map Grid.ofRows
private theorem box12184_13_gram75_left_eq : splitChild? row12184Orientation.signs box12184_13_gram75_run0 0 0 0 7 (186800457873884) false = box12184_13_gram75_left := by decide +kernel

private def box12184_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram75_run0 0 0 0 7 (186800457873884) true).map Grid.toRows)
private def box12184_13_gram75_right : Option (Grid 12) := box12184_13_gram75_rightRows.map Grid.ofRows
private theorem box12184_13_gram75_right_eq : splitChild? row12184Orientation.signs box12184_13_gram75_run0 0 0 0 7 (186800457873884) true = box12184_13_gram75_right := by decide +kernel

private def box12184_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram75_left.bind (run row12184Orientation.signs 4 0xa6b5653263705170))).map Grid.toRows)
private def box12184_13_gram76_run0 : Option (Grid 12) := box12184_13_gram76_run0Rows.map Grid.ofRows
private theorem box12184_13_gram76_run0_eq : (box12184_13_gram75_left.bind (run row12184Orientation.signs 4 0xa6b5653263705170)) = box12184_13_gram76_run0 := by decide +kernel

private theorem box12184_13_gram76_run : box12184_13_gram75_left.bind (run row12184Orientation.signs 4 0xa6b5653263705170) = box12184_13_gram76_run0 :=
  box12184_13_gram76_run0_eq

private def box12184_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram76_run0 0 0 0 5 (152310706543933) false).map Grid.toRows)
private def box12184_13_gram76_left : Option (Grid 12) := box12184_13_gram76_leftRows.map Grid.ofRows
private theorem box12184_13_gram76_left_eq : splitChild? row12184Orientation.signs box12184_13_gram76_run0 0 0 0 5 (152310706543933) false = box12184_13_gram76_left := by decide +kernel

private def box12184_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram76_run0 0 0 0 5 (152310706543933) true).map Grid.toRows)
private def box12184_13_gram76_right : Option (Grid 12) := box12184_13_gram76_rightRows.map Grid.ofRows
private theorem box12184_13_gram76_right_eq : splitChild? row12184Orientation.signs box12184_13_gram76_run0 0 0 0 5 (152310706543933) true = box12184_13_gram76_right := by decide +kernel

private def box12184_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram76_left.bind (run row12184Orientation.signs 25 0xa3b7b6a7a675b37553a0213086b9a3b7b37580a3b073653253a032a0a2505130a3b753b7b0a5b3756375a075b3a253a0a250))).map Grid.toRows)
private def box12184_13_gram77_run0 : Option (Grid 12) := box12184_13_gram77_run0Rows.map Grid.ofRows
private theorem box12184_13_gram77_run0_eq : (box12184_13_gram76_left.bind (run row12184Orientation.signs 25 0xa3b7b6a7a675b37553a0213086b9a3b7b37580a3b073653253a032a0a2505130a3b753b7b0a5b3756375a075b3a253a0a250)) = box12184_13_gram77_run0 := by decide +kernel

private theorem box12184_13_gram77_run : box12184_13_gram76_left.bind (run row12184Orientation.signs 25 0xa3b7b6a7a675b37553a0213086b9a3b7b37580a3b073653253a032a0a2505130a3b753b7b0a5b3756375a075b3a253a0a250) = box12184_13_gram77_run0 :=
  box12184_13_gram77_run0_eq

private def box12184_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram77_run0 0 0 0 7 (175720693893040) false).map Grid.toRows)
private def box12184_13_gram77_left : Option (Grid 12) := box12184_13_gram77_leftRows.map Grid.ofRows
private theorem box12184_13_gram77_left_eq : splitChild? row12184Orientation.signs box12184_13_gram77_run0 0 0 0 7 (175720693893040) false = box12184_13_gram77_left := by decide +kernel

private def box12184_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram77_run0 0 0 0 7 (175720693893040) true).map Grid.toRows)
private def box12184_13_gram77_right : Option (Grid 12) := box12184_13_gram77_rightRows.map Grid.ofRows
private theorem box12184_13_gram77_right_eq : splitChild? row12184Orientation.signs box12184_13_gram77_run0 0 0 0 7 (175720693893040) true = box12184_13_gram77_right := by decide +kernel

private def box12184_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram77_left.bind (run row12184Orientation.signs 32 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a380a3b173b073a253653240b140a1a8b086b032a0a13086b9a3b7a1b7b6a7b986a675b3756375b175b075a075b173b073a253653286b063705370517071305120))).map Grid.toRows)
private def box12184_13_gram78_run0 : Option (Grid 12) := box12184_13_gram78_run0Rows.map Grid.ofRows
private theorem box12184_13_gram78_run0_eq : (box12184_13_gram77_left.bind (run row12184Orientation.signs 32 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a380a3b173b073a253653240b140a1a8b086b032a0a13086b9a3b7a1b7b6a7b986a675b3756375b175b075a075b173b073a253653286b063705370517071305120)) = box12184_13_gram78_run0 := by decide +kernel

private def box12184_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram78_run0.bind (run row12184Orientation.signs 27 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a3))).map Grid.toRows)
private def box12184_13_gram78_run32 : Option (Grid 12) := box12184_13_gram78_run32Rows.map Grid.ofRows
private theorem box12184_13_gram78_run32_eq : (box12184_13_gram78_run0.bind (run row12184Orientation.signs 27 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a3)) = box12184_13_gram78_run32 := by decide +kernel

private theorem box12184_13_gram78_run : box12184_13_gram77_left.bind (run row12184Orientation.signs 59 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a380a3b173b073a253653240b140a1a8b086b032a0a13086b9a3b7a1b7b6a7b986a675b3756375b175b075a075b173b073a253653286b063705370517071305120) = box12184_13_gram78_run32 :=
  run_from_eq row12184Orientation.signs 32 27 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a380a3b173b073a253653240b140a1a8b086b032a0a13086b9a3b7a1b7b6a7b986a675b3756375b175b075a075b173b073a253653286b063705370517071305120 box12184_13_gram78_run0_eq (box12184_13_gram78_run32_eq)

def box12184_13_gram78 : Tree 12 := .close 59 0x65406498409890b68496b986607560739062653264b140b186b061b0b4a084a054a032a086b992b8b6a7b986b2a5a675637561a482a380a3b173b073a253653240b140a1a8b086b032a0a13086b9a3b7a1b7b6a7b986a675b3756375b175b075a075b173b073a253653286b063705370517071305120
private theorem box12184_13_gram78_checked : box12184_13_gram78.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram78_run (by decide +kernel)

private def box12184_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram77_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a086b9a3b7b6a792b6b986a675b37580a36532a8b086b053a032a06370b170a25086b9b6a7b986b0a5a675b075a075607580a36532a8b086b06370617071306130))).map Grid.toRows)
private def box12184_13_gram79_run0 : Option (Grid 12) := box12184_13_gram79_run0Rows.map Grid.ofRows
private theorem box12184_13_gram79_run0_eq : (box12184_13_gram77_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a086b9a3b7b6a792b6b986a675b37580a36532a8b086b053a032a06370b170a25086b9b6a7b986b0a5a675b075a075607580a36532a8b086b06370617071306130)) = box12184_13_gram79_run0 := by decide +kernel

private def box12184_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram79_run0.bind (run row12184Orientation.signs 15 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a0))).map Grid.toRows)
private def box12184_13_gram79_run32 : Option (Grid 12) := box12184_13_gram79_run32Rows.map Grid.ofRows
private theorem box12184_13_gram79_run32_eq : (box12184_13_gram79_run0.bind (run row12184Orientation.signs 15 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a0)) = box12184_13_gram79_run32 := by decide +kernel

private theorem box12184_13_gram79_run : box12184_13_gram77_right.bind (run row12184Orientation.signs 47 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a086b9a3b7b6a792b6b986a675b37580a36532a8b086b053a032a06370b170a25086b9b6a7b986b0a5a675b075a075607580a36532a8b086b06370617071306130) = box12184_13_gram79_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a086b9a3b7b6a792b6b986a675b37580a36532a8b086b053a032a06370b170a25086b9b6a7b986b0a5a675b075a075607580a36532a8b086b06370617071306130 box12184_13_gram79_run0_eq (box12184_13_gram79_run32_eq)

def box12184_13_gram79 : Tree 12 := .close 47 0xb19691a461a4b173b980a980a13090b6b986b37580a39062a8b086b053a086b9a3b7b6a792b6b986a675b37580a36532a8b086b053a032a06370b170a25086b9b6a7b986b0a5a675b075a075607580a36532a8b086b06370617071306130
private theorem box12184_13_gram79_checked : box12184_13_gram79.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram79_run (by decide +kernel)

def box12184_13_gram77 : Tree 12 := .split 25 0xa3b7b6a7a675b37553a0213086b9a3b7b37580a3b073653253a032a0a2505130a3b753b7b0a5b3756375a075b3a253a0a250 0 7 (175720693893040) box12184_13_gram78 box12184_13_gram79
private theorem box12184_13_gram77_checked : box12184_13_gram77.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram77_run box12184_13_gram77_left_eq box12184_13_gram77_right_eq box12184_13_gram78_checked box12184_13_gram79_checked

private def box12184_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram76_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986a675b375637580a390626532a8b086b053a0213086b9a3b7b6a792b6b2a5a675b37580a3b3a2653253a0b2a032a06370a250b130b0a5a0756075b3a2a0526052))).map Grid.toRows)
private def box12184_13_gram80_run0 : Option (Grid 12) := box12184_13_gram80_run0Rows.map Grid.ofRows
private theorem box12184_13_gram80_run0_eq : (box12184_13_gram76_right.bind (run row12184Orientation.signs 32 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986a675b375637580a390626532a8b086b053a0213086b9a3b7b6a792b6b2a5a675b37580a3b3a2653253a0b2a032a06370a250b130b0a5a0756075b3a2a0526052)) = box12184_13_gram80_run0 := by decide +kernel

private def box12184_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram80_run0.bind (run row12184Orientation.signs 21 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986))).map Grid.toRows)
private def box12184_13_gram80_run32 : Option (Grid 12) := box12184_13_gram80_run32Rows.map Grid.ofRows
private theorem box12184_13_gram80_run32_eq : (box12184_13_gram80_run0.bind (run row12184Orientation.signs 21 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986)) = box12184_13_gram80_run32 := by decide +kernel

private theorem box12184_13_gram80_run : box12184_13_gram76_right.bind (run row12184Orientation.signs 53 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986a675b375637580a390626532a8b086b053a0213086b9a3b7b6a792b6b2a5a675b37580a3b3a2653253a0b2a032a06370a250b130b0a5a0756075b3a2a0526052) = box12184_13_gram80_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986a675b375637580a390626532a8b086b053a0213086b9a3b7b6a792b6b2a5a675b37580a3b3a2653253a0b2a032a06370a250b130b0a5a0756075b3a2a0526052 box12184_13_gram80_run0_eq (box12184_13_gram80_run32_eq)

def box12184_13_gram80 : Tree 12 := .close 53 0xb19691a461a4b1a264b021a0b980a98090b690a480a340a1a8b0b980a980a1306130a3b7b6a790b6b986a675b375637580a390626532a8b086b053a0213086b9a3b7b6a792b6b2a5a675b37580a3b3a2653253a0b2a032a06370a250b130b0a5a0756075b3a2a0526052
private theorem box12184_13_gram80_checked : box12184_13_gram80.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram80_run (by decide +kernel)

def box12184_13_gram76 : Tree 12 := .split 4 0xa6b5653263705170 0 5 (152310706543933) box12184_13_gram77 box12184_13_gram80
private theorem box12184_13_gram76_checked : box12184_13_gram76.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram76_run box12184_13_gram76_left_eq box12184_13_gram76_right_eq box12184_13_gram77_checked box12184_13_gram80_checked

private def box12184_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram75_right.bind (run row12184Orientation.signs 32 0x409890b6b986b0a5a07580a350a2906240b186b0b4a084a0b1a0b130a13086b9a3b7b6a7b0a792b6b986b0a5b675a675a07580a350a240a1a8b0a6b086b0b3a0a130652070ba86b9b9a7b0a7b075a075607580a3a073))).map Grid.toRows)
private def box12184_13_gram81_run0 : Option (Grid 12) := box12184_13_gram81_run0Rows.map Grid.ofRows
private theorem box12184_13_gram81_run0_eq : (box12184_13_gram75_right.bind (run row12184Orientation.signs 32 0x409890b6b986b0a5a07580a350a2906240b186b0b4a084a0b1a0b130a13086b9a3b7b6a7b0a792b6b986b0a5b675a675a07580a350a240a1a8b0a6b086b0b3a0a130652070ba86b9b9a7b0a7b075a075607580a3a073)) = box12184_13_gram81_run0 := by decide +kernel

private def box12184_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram81_run0.bind (run row12184Orientation.signs 11 0x409890b6b986b0a5a07580a350a2906240b186b0b4a0))).map Grid.toRows)
private def box12184_13_gram81_run32 : Option (Grid 12) := box12184_13_gram81_run32Rows.map Grid.ofRows
private theorem box12184_13_gram81_run32_eq : (box12184_13_gram81_run0.bind (run row12184Orientation.signs 11 0x409890b6b986b0a5a07580a350a2906240b186b0b4a0)) = box12184_13_gram81_run32 := by decide +kernel

private theorem box12184_13_gram81_run : box12184_13_gram75_right.bind (run row12184Orientation.signs 43 0x409890b6b986b0a5a07580a350a2906240b186b0b4a084a0b1a0b130a13086b9a3b7b6a7b0a792b6b986b0a5b675a675a07580a350a240a1a8b0a6b086b0b3a0a130652070ba86b9b9a7b0a7b075a075607580a3a073) = box12184_13_gram81_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x409890b6b986b0a5a07580a350a2906240b186b0b4a084a0b1a0b130a13086b9a3b7b6a7b0a792b6b986b0a5b675a675a07580a350a240a1a8b0a6b086b0b3a0a130652070ba86b9b9a7b0a7b075a075607580a3a073 box12184_13_gram81_run0_eq (box12184_13_gram81_run32_eq)

def box12184_13_gram81 : Tree 12 := .close 43 0x409890b6b986b0a5a07580a350a2906240b186b0b4a084a0b1a0b130a13086b9a3b7b6a7b0a792b6b986b0a5b675a675a07580a350a240a1a8b0a6b086b0b3a0a130652070ba86b9b9a7b0a7b075a075607580a3a073
private theorem box12184_13_gram81_checked : box12184_13_gram81.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram81_run (by decide +kernel)

def box12184_13_gram75 : Tree 12 := .split 8 0x32a0a2505310a0756075a05260525170 0 7 (186800457873884) box12184_13_gram76 box12184_13_gram81
theorem box12184_13_gram75_checked : box12184_13_gram75.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram75_run box12184_13_gram75_left_eq box12184_13_gram75_right_eq box12184_13_gram76_checked box12184_13_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
