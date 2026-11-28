module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram71_right.bind (run row12184Orientation.signs 9 0x53a032a0a2505310a0756075a05260525170))).map Grid.toRows)
private def box12184_14_gram83_run0 : Option (Grid 12) := box12184_14_gram83_run0Rows.map Grid.ofRows
private theorem box12184_14_gram83_run0_eq : (box12184_14_gram71_right.bind (run row12184Orientation.signs 9 0x53a032a0a2505310a0756075a05260525170)) = box12184_14_gram83_run0 := by decide +kernel

private theorem box12184_14_gram83_run : box12184_14_gram71_right.bind (run row12184Orientation.signs 9 0x53a032a0a2505310a0756075a05260525170) = box12184_14_gram83_run0 :=
  box12184_14_gram83_run0_eq

private def box12184_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram83_run0 0 0 0 7 (187252933878527) false).map Grid.toRows)
private def box12184_14_gram83_left : Option (Grid 12) := box12184_14_gram83_leftRows.map Grid.ofRows
private theorem box12184_14_gram83_left_eq : splitChild? row12184Orientation.signs box12184_14_gram83_run0 0 0 0 7 (187252933878527) false = box12184_14_gram83_left := by decide +kernel

private def box12184_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram83_run0 0 0 0 7 (187252933878527) true).map Grid.toRows)
private def box12184_14_gram83_right : Option (Grid 12) := box12184_14_gram83_rightRows.map Grid.ofRows
private theorem box12184_14_gram83_right_eq : splitChild? row12184Orientation.signs box12184_14_gram83_run0 0 0 0 7 (187252933878527) true = box12184_14_gram83_right := by decide +kernel

private def box12184_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram83_left.bind (run row12184Orientation.signs 6 0xa6b5b675b265653263705170))).map Grid.toRows)
private def box12184_14_gram84_run0 : Option (Grid 12) := box12184_14_gram84_run0Rows.map Grid.ofRows
private theorem box12184_14_gram84_run0_eq : (box12184_14_gram83_left.bind (run row12184Orientation.signs 6 0xa6b5b675b265653263705170)) = box12184_14_gram84_run0 := by decide +kernel

private theorem box12184_14_gram84_run : box12184_14_gram83_left.bind (run row12184Orientation.signs 6 0xa6b5b675b265653263705170) = box12184_14_gram84_run0 :=
  box12184_14_gram84_run0_eq

private def box12184_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram84_run0 0 0 0 5 (152907215653819) false).map Grid.toRows)
private def box12184_14_gram84_left : Option (Grid 12) := box12184_14_gram84_leftRows.map Grid.ofRows
private theorem box12184_14_gram84_left_eq : splitChild? row12184Orientation.signs box12184_14_gram84_run0 0 0 0 5 (152907215653819) false = box12184_14_gram84_left := by decide +kernel

private def box12184_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram84_run0 0 0 0 5 (152907215653819) true).map Grid.toRows)
private def box12184_14_gram84_right : Option (Grid 12) := box12184_14_gram84_rightRows.map Grid.ofRows
private theorem box12184_14_gram84_right_eq : splitChild? row12184Orientation.signs box12184_14_gram84_run0 0 0 0 5 (152907215653819) true = box12184_14_gram84_right := by decide +kernel

private def box12184_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram84_left.bind (run row12184Orientation.signs 32 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253653286b053a032a086b9a3b7b6a787b6b986a675b37580a3b073a253653286b053a0513086b9a3b753b7b6a7b0a5a675b3756375a075b3a2653253a032a0a250))).map Grid.toRows)
private def box12184_14_gram85_run0 : Option (Grid 12) := box12184_14_gram85_run0Rows.map Grid.ofRows
private theorem box12184_14_gram85_run0_eq : (box12184_14_gram84_left.bind (run row12184Orientation.signs 32 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253653286b053a032a086b9a3b7b6a787b6b986a675b37580a3b073a253653286b053a0513086b9a3b753b7b6a7b0a5a675b3756375a075b3a2653253a032a0a250)) = box12184_14_gram85_run0 := by decide +kernel

private def box12184_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram85_run0.bind (run row12184Orientation.signs 26 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253))).map Grid.toRows)
private def box12184_14_gram85_run32 : Option (Grid 12) := box12184_14_gram85_run32Rows.map Grid.ofRows
private theorem box12184_14_gram85_run32_eq : (box12184_14_gram85_run0.bind (run row12184Orientation.signs 26 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253)) = box12184_14_gram85_run32 := by decide +kernel

private theorem box12184_14_gram85_run : box12184_14_gram84_left.bind (run row12184Orientation.signs 58 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253653286b053a032a086b9a3b7b6a787b6b986a675b37580a3b073a253653286b053a0513086b9a3b753b7b6a7b0a5a675b3756375a075b3a2653253a032a0a250) = box12184_14_gram85_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253653286b053a032a086b9a3b7b6a787b6b986a675b37580a3b073a253653286b053a0513086b9a3b753b7b6a7b0a5a675b3756375a075b3a2653253a032a0a250 box12184_14_gram85_run0_eq (box12184_14_gram85_run32_eq)

private def box12184_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram85_run32 0 0 0 7 (176214689946537) false).map Grid.toRows)
private def box12184_14_gram85_left : Option (Grid 12) := box12184_14_gram85_leftRows.map Grid.ofRows
private theorem box12184_14_gram85_left_eq : splitChild? row12184Orientation.signs box12184_14_gram85_run32 0 0 0 7 (176214689946537) false = box12184_14_gram85_left := by decide +kernel

private def box12184_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram85_run32 0 0 0 7 (176214689946537) true).map Grid.toRows)
private def box12184_14_gram85_right : Option (Grid 12) := box12184_14_gram85_rightRows.map Grid.ofRows
private theorem box12184_14_gram85_right_eq : splitChild? row12184Orientation.signs box12184_14_gram85_run32 0 0 0 7 (176214689946537) true = box12184_14_gram85_right := by decide +kernel

private def box12184_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram85_left.bind (run row12184Orientation.signs 32 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b1738173b073a253653240b140a1a8b087b086b032a0b1705170b130a130512086b9a3b7b6a7a675b3756375b075a075b073a253653232a063705370217072507130))).map Grid.toRows)
private def box12184_14_gram86_run0 : Option (Grid 12) := box12184_14_gram86_run0Rows.map Grid.ofRows
private theorem box12184_14_gram86_run0_eq : (box12184_14_gram85_left.bind (run row12184Orientation.signs 32 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b1738173b073a253653240b140a1a8b087b086b032a0b1705170b130a130512086b9a3b7b6a7a675b3756375b075a075b073a253653232a063705370217072507130)) = box12184_14_gram86_run0 := by decide +kernel

private def box12184_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram86_run0.bind (run row12184Orientation.signs 29 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b173))).map Grid.toRows)
private def box12184_14_gram86_run32 : Option (Grid 12) := box12184_14_gram86_run32Rows.map Grid.ofRows
private theorem box12184_14_gram86_run32_eq : (box12184_14_gram86_run0.bind (run row12184Orientation.signs 29 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b173)) = box12184_14_gram86_run32 := by decide +kernel

private theorem box12184_14_gram86_run : box12184_14_gram85_left.bind (run row12184Orientation.signs 61 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b1738173b073a253653240b140a1a8b087b086b032a0b1705170b130a130512086b9a3b7b6a7a675b3756375b075a075b073a253653232a063705370217072507130) = box12184_14_gram86_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b1738173b073a253653240b140a1a8b087b086b032a0b1705170b130a130512086b9a3b7b6a7a675b3756375b075a075b073a253653232a063705370217072507130 box12184_14_gram86_run0_eq (box12184_14_gram86_run32_eq)

def box12184_14_gram86 : Tree 12 := .close 61 0x61a4a16464b061b0b4a06498b6a78496a67561a4653264b140b186b061b0b4a084a032a086b9a1b7b6a7b986a6756375b17561a480a3a183b1738173b073a253653240b140a1a8b087b086b032a0b1705170b130a130512086b9a3b7b6a7a675b3756375b075a075b073a253653232a063705370217072507130
private theorem box12184_14_gram86_checked : box12184_14_gram86.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram86_run (by decide +kernel)

private def box12184_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram85_right.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b37580a39062653240a1a8b086b053a032a06370b170a250a13086b9b6a792b6b986b0a5a675b075a075607580a36532a8b086b053a0b2a032a06370617071306130))).map Grid.toRows)
private def box12184_14_gram87_run0 : Option (Grid 12) := box12184_14_gram87_run0Rows.map Grid.ofRows
private theorem box12184_14_gram87_run0_eq : (box12184_14_gram85_right.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b37580a39062653240a1a8b086b053a032a06370b170a250a13086b9b6a792b6b986b0a5a675b075a075607580a36532a8b086b053a0b2a032a06370617071306130)) = box12184_14_gram87_run0 := by decide +kernel

private def box12184_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram87_run0.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b375))).map Grid.toRows)
private def box12184_14_gram87_run32 : Option (Grid 12) := box12184_14_gram87_run32Rows.map Grid.ofRows
private theorem box12184_14_gram87_run32_eq : (box12184_14_gram87_run0.bind (run row12184Orientation.signs 32 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b375)) = box12184_14_gram87_run32 := by decide +kernel

private def box12184_14_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram87_run32.bind (run row12184Orientation.signs 17 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0))).map Grid.toRows)
private def box12184_14_gram87_run64 : Option (Grid 12) := box12184_14_gram87_run64Rows.map Grid.ofRows
private theorem box12184_14_gram87_run64_eq : (box12184_14_gram87_run32.bind (run row12184Orientation.signs 17 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0)) = box12184_14_gram87_run64 := by decide +kernel

private theorem box12184_14_gram87_run : box12184_14_gram85_right.bind (run row12184Orientation.signs 81 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b37580a39062653240a1a8b086b053a032a06370b170a250a13086b9b6a792b6b986b0a5a675b075a075607580a36532a8b086b053a0b2a032a06370617071306130) = box12184_14_gram87_run64 :=
  run_from_eq row12184Orientation.signs 32 49 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b37580a39062653240a1a8b086b053a032a06370b170a250a13086b9b6a792b6b986b0a5a675b075a075607580a36532a8b086b053a0b2a032a06370617071306130 box12184_14_gram87_run0_eq (run_from_eq row12184Orientation.signs 32 17 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b375 box12184_14_gram87_run32_eq (box12184_14_gram87_run64_eq))

def box12184_14_gram87 : Tree 12 := .close 81 0x6310619881b791b6b196819687b591a461a48694b173817364b186b085a0b4a084a0b980a980a1306498a3b7b6a790b68496b98687b5a675b37561a480a3b173653240a1a8b086b064b085a0b4a084a053a032a0a13086b9a3b7b6a7b986a675b37580a39062653240a1a8b086b053a032a06370b170a250a13086b9b6a792b6b986b0a5a675b075a075607580a36532a8b086b053a0b2a032a06370617071306130
private theorem box12184_14_gram87_checked : box12184_14_gram87.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram87_run (by decide +kernel)

def box12184_14_gram85 : Tree 12 := .split 58 0xa3b7b6a7a675b37580a3b073a2536532a8b053a032a086b9a3b7b986b375637553a086b9a3b7b6a7b986a675b37580a3b073a253653286b053a032a086b9a3b7b6a787b6b986a675b37580a3b073a253653286b053a0513086b9a3b753b7b6a7b0a5a675b3756375a075b3a2653253a032a0a250 0 7 (176214689946537) box12184_14_gram86 box12184_14_gram87
private theorem box12184_14_gram85_checked : box12184_14_gram85.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram85_run box12184_14_gram85_left_eq box12184_14_gram85_right_eq box12184_14_gram86_checked box12184_14_gram87_checked

private def box12184_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram84_right.bind (run row12184Orientation.signs 32 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b9a3b7b6a792b6b986a675b375637580a3a8b086b053a0b2a032a06370a250652086b953b7b6a7b0a5a675a0756075b3a2a0526052653232a0a2505310))).map Grid.toRows)
private def box12184_14_gram88_run0 : Option (Grid 12) := box12184_14_gram88_run0Rows.map Grid.ofRows
private theorem box12184_14_gram88_run0_eq : (box12184_14_gram84_right.bind (run row12184Orientation.signs 32 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b9a3b7b6a792b6b986a675b375637580a3a8b086b053a0b2a032a06370a250652086b953b7b6a7b0a5a675a0756075b3a2a0526052653232a0a2505310)) = box12184_14_gram88_run0 := by decide +kernel

private def box12184_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram88_run0.bind (run row12184Orientation.signs 26 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0))).map Grid.toRows)
private def box12184_14_gram88_run32 : Option (Grid 12) := box12184_14_gram88_run32Rows.map Grid.ofRows
private theorem box12184_14_gram88_run32_eq : (box12184_14_gram88_run0.bind (run row12184Orientation.signs 26 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0)) = box12184_14_gram88_run32 := by decide +kernel

private theorem box12184_14_gram88_run : box12184_14_gram84_right.bind (run row12184Orientation.signs 58 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b9a3b7b6a792b6b986a675b375637580a3a8b086b053a0b2a032a06370a250652086b953b7b6a7b0a5a675a0756075b3a2a0526052653232a0a2505310) = box12184_14_gram88_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b9a3b7b6a792b6b986a675b375637580a3a8b086b053a0b2a032a06370a250652086b953b7b6a7b0a5a675a0756075b3a2a0526052653232a0a2505310 box12184_14_gram88_run0_eq (box12184_14_gram88_run32_eq)

def box12184_14_gram88 : Tree 12 := .close 58 0xa094403143a0a9804310409890b680a340a1a8b084a0b980a130a3b7b6a790b6b986a675b37580a39062653240a1a8b086b053a0a13086b9a3b7b6a792b6b986a675b375637580a3a8b086b053a0b2a032a06370a250652086b953b7b6a7b0a5a675a0756075b3a2a0526052653232a0a2505310
private theorem box12184_14_gram88_checked : box12184_14_gram88.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram88_run (by decide +kernel)

def box12184_14_gram84 : Tree 12 := .split 6 0xa6b5b675b265653263705170 0 5 (152907215653819) box12184_14_gram85 box12184_14_gram88
private theorem box12184_14_gram84_checked : box12184_14_gram84.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram84_run box12184_14_gram84_left_eq box12184_14_gram84_right_eq box12184_14_gram85_checked box12184_14_gram88_checked

private def box12184_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram83_right.bind (run row12184Orientation.signs 1 0xa570))).map Grid.toRows)
private def box12184_14_gram89_run0 : Option (Grid 12) := box12184_14_gram89_run0Rows.map Grid.ofRows
private theorem box12184_14_gram89_run0_eq : (box12184_14_gram83_right.bind (run row12184Orientation.signs 1 0xa570)) = box12184_14_gram89_run0 := by decide +kernel

private theorem box12184_14_gram89_run : box12184_14_gram83_right.bind (run row12184Orientation.signs 1 0xa570) = box12184_14_gram89_run0 :=
  box12184_14_gram89_run0_eq

def box12184_14_gram89 : Tree 12 := .close 1 0xa570
private theorem box12184_14_gram89_checked : box12184_14_gram89.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram89_run (by decide +kernel)

def box12184_14_gram83 : Tree 12 := .split 9 0x53a032a0a2505310a0756075a05260525170 0 7 (187252933878527) box12184_14_gram84 box12184_14_gram89
theorem box12184_14_gram83_checked : box12184_14_gram83.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram83_run box12184_14_gram83_left_eq box12184_14_gram83_right_eq box12184_14_gram84_checked box12184_14_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
