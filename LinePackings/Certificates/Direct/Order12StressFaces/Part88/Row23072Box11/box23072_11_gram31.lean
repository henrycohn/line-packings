module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram25_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23072_11_gram31_run0 : Option (Grid 12) := box23072_11_gram31_run0Rows.map Grid.ofRows
private theorem box23072_11_gram31_run0_eq : (box23072_11_gram25_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_11_gram31_run0 := by decide +kernel

private theorem box23072_11_gram31_run : box23072_11_gram25_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_11_gram31_run0 :=
  box23072_11_gram31_run0_eq

private def box23072_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram31_run0 0 0 1 11 (103857954392575) false).map Grid.toRows)
private def box23072_11_gram31_left : Option (Grid 12) := box23072_11_gram31_leftRows.map Grid.ofRows
private theorem box23072_11_gram31_left_eq : splitChild? row23072Orientation.signs box23072_11_gram31_run0 0 0 1 11 (103857954392575) false = box23072_11_gram31_left := by decide +kernel

private def box23072_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram31_run0 0 0 1 11 (103857954392575) true).map Grid.toRows)
private def box23072_11_gram31_right : Option (Grid 12) := box23072_11_gram31_rightRows.map Grid.ofRows
private theorem box23072_11_gram31_right_eq : splitChild? row23072Orientation.signs box23072_11_gram31_run0 0 0 1 11 (103857954392575) true = box23072_11_gram31_right := by decide +kernel

private def box23072_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram31_left.bind (run row23072Orientation.signs 7 0xa19454b191b0b490b960b460b051))).map Grid.toRows)
private def box23072_11_gram32_run0 : Option (Grid 12) := box23072_11_gram32_run0Rows.map Grid.ofRows
private theorem box23072_11_gram32_run0_eq : (box23072_11_gram31_left.bind (run row23072Orientation.signs 7 0xa19454b191b0b490b960b460b051)) = box23072_11_gram32_run0 := by decide +kernel

private theorem box23072_11_gram32_run : box23072_11_gram31_left.bind (run row23072Orientation.signs 7 0xa19454b191b0b490b960b460b051) = box23072_11_gram32_run0 :=
  box23072_11_gram32_run0_eq

private def box23072_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram32_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23072_11_gram32_left : Option (Grid 12) := box23072_11_gram32_leftRows.map Grid.ofRows
private theorem box23072_11_gram32_left_eq : splitChild? row23072Orientation.signs box23072_11_gram32_run0 0 0 0 5 (197479361566427) false = box23072_11_gram32_left := by decide +kernel

private def box23072_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram32_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23072_11_gram32_right : Option (Grid 12) := box23072_11_gram32_rightRows.map Grid.ofRows
private theorem box23072_11_gram32_right_eq : splitChild? row23072Orientation.signs box23072_11_gram32_run0 0 0 0 5 (197479361566427) true = box23072_11_gram32_right := by decide +kernel

private def box23072_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram32_left.bind (run row23072Orientation.signs 32 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164b490649040b1b4a1b490a1b8a8b1a8614061a187a16486b1a8616490b960a16460527132867161b07120321061b57385705365b27032b251b051325021505310))).map Grid.toRows)
private def box23072_11_gram33_run0 : Option (Grid 12) := box23072_11_gram33_run0Rows.map Grid.ofRows
private theorem box23072_11_gram33_run0_eq : (box23072_11_gram32_left.bind (run row23072Orientation.signs 32 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164b490649040b1b4a1b490a1b8a8b1a8614061a187a16486b1a8616490b960a16460527132867161b07120321061b57385705365b27032b251b051325021505310)) = box23072_11_gram33_run0 := by decide +kernel

private def box23072_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram33_run0.bind (run row23072Orientation.signs 17 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164))).map Grid.toRows)
private def box23072_11_gram33_run32 : Option (Grid 12) := box23072_11_gram33_run32Rows.map Grid.ofRows
private theorem box23072_11_gram33_run32_eq : (box23072_11_gram33_run0.bind (run row23072Orientation.signs 17 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164)) = box23072_11_gram33_run32 := by decide +kernel

private theorem box23072_11_gram33_run : box23072_11_gram32_left.bind (run row23072Orientation.signs 49 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164b490649040b1b4a1b490a1b8a8b1a8614061a187a16486b1a8616490b960a16460527132867161b07120321061b57385705365b27032b251b051325021505310) = box23072_11_gram33_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164b490649040b1b4a1b490a1b8a8b1a8614061a187a16486b1a8616490b960a16460527132867161b07120321061b57385705365b27032b251b051325021505310 box23072_11_gram33_run0_eq (box23072_11_gram33_run32_eq)

private def box23072_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram33_run32 0 0 1 11 (98260669822041) false).map Grid.toRows)
private def box23072_11_gram33_left : Option (Grid 12) := box23072_11_gram33_leftRows.map Grid.ofRows
private theorem box23072_11_gram33_left_eq : splitChild? row23072Orientation.signs box23072_11_gram33_run32 0 0 1 11 (98260669822041) false = box23072_11_gram33_left := by decide +kernel

private def box23072_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram33_run32 0 0 1 11 (98260669822041) true).map Grid.toRows)
private def box23072_11_gram33_right : Option (Grid 12) := box23072_11_gram33_rightRows.map Grid.ofRows
private theorem box23072_11_gram33_right_eq : splitChild? row23072Orientation.signs box23072_11_gram33_run32 0 0 1 11 (98260669822041) true = box23072_11_gram33_right := by decide +kernel

private def box23072_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram33_left.bind (run row23072Orientation.signs 8 0xa875a8b4a5b485b484b154b1b481b490))).map Grid.toRows)
private def box23072_11_gram34_run0 : Option (Grid 12) := box23072_11_gram34_run0Rows.map Grid.ofRows
private theorem box23072_11_gram34_run0_eq : (box23072_11_gram33_left.bind (run row23072Orientation.signs 8 0xa875a8b4a5b485b484b154b1b481b490)) = box23072_11_gram34_run0 := by decide +kernel

private theorem box23072_11_gram34_run : box23072_11_gram33_left.bind (run row23072Orientation.signs 8 0xa875a8b4a5b485b484b154b1b481b490) = box23072_11_gram34_run0 :=
  box23072_11_gram34_run0_eq

def box23072_11_gram34 : Tree 12 := .close 8 0xa875a8b4a5b485b484b154b1b481b490
private theorem box23072_11_gram34_checked : box23072_11_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram34_run (by decide +kernel)

private def box23072_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram33_right.bind (run row23072Orientation.signs 8 0xb094b06440b1b481b96084bab481b051))).map Grid.toRows)
private def box23072_11_gram35_run0 : Option (Grid 12) := box23072_11_gram35_run0Rows.map Grid.ofRows
private theorem box23072_11_gram35_run0_eq : (box23072_11_gram33_right.bind (run row23072Orientation.signs 8 0xb094b06440b1b481b96084bab481b051)) = box23072_11_gram35_run0 := by decide +kernel

private theorem box23072_11_gram35_run : box23072_11_gram33_right.bind (run row23072Orientation.signs 8 0xb094b06440b1b481b96084bab481b051) = box23072_11_gram35_run0 :=
  box23072_11_gram35_run0_eq

def box23072_11_gram35 : Tree 12 := .close 8 0xb094b06440b1b481b96084bab481b051
private theorem box23072_11_gram35_checked : box23072_11_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram35_run (by decide +kernel)

def box23072_11_gram33 : Tree 12 := .split 49 0x84b18461649086b1618486b1618486b184ba618486b140b1b4a184baa58761a4a164b490649040b1b4a1b490a1b8a8b1a8614061a187a16486b1a8616490b960a16460527132867161b07120321061b57385705365b27032b251b051325021505310 1 11 (98260669822041) box23072_11_gram34 box23072_11_gram35
private theorem box23072_11_gram33_checked : box23072_11_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram33_run box23072_11_gram33_left_eq box23072_11_gram33_right_eq box23072_11_gram34_checked box23072_11_gram35_checked

private def box23072_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram32_right.bind (run row23072Orientation.signs 19 0xa3b8a8613210a164a064a1948493435143b091b061b0b490b96061b598b3b351b05121505310))).map Grid.toRows)
private def box23072_11_gram36_run0 : Option (Grid 12) := box23072_11_gram36_run0Rows.map Grid.ofRows
private theorem box23072_11_gram36_run0_eq : (box23072_11_gram32_right.bind (run row23072Orientation.signs 19 0xa3b8a8613210a164a064a1948493435143b091b061b0b490b96061b598b3b351b05121505310)) = box23072_11_gram36_run0 := by decide +kernel

private theorem box23072_11_gram36_run : box23072_11_gram32_right.bind (run row23072Orientation.signs 19 0xa3b8a8613210a164a064a1948493435143b091b061b0b490b96061b598b3b351b05121505310) = box23072_11_gram36_run0 :=
  box23072_11_gram36_run0_eq

private def box23072_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram36_run0 0 0 1 11 (98260669822041) false).map Grid.toRows)
private def box23072_11_gram36_left : Option (Grid 12) := box23072_11_gram36_leftRows.map Grid.ofRows
private theorem box23072_11_gram36_left_eq : splitChild? row23072Orientation.signs box23072_11_gram36_run0 0 0 1 11 (98260669822041) false = box23072_11_gram36_left := by decide +kernel

private def box23072_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram36_run0 0 0 1 11 (98260669822041) true).map Grid.toRows)
private def box23072_11_gram36_right : Option (Grid 12) := box23072_11_gram36_rightRows.map Grid.ofRows
private theorem box23072_11_gram36_right_eq : splitChild? row23072Orientation.signs box23072_11_gram36_run0 0 0 1 11 (98260669822041) true = box23072_11_gram36_right := by decide +kernel

private def box23072_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram36_left.bind (run row23072Orientation.signs 32 0xb983984384b1b48143814351b490984084ba81baa1b843a5a1b48053a8b1a5b184b154b180b140b1b4a1b49081baa3b8a1b8a164a8b140b1a861846161b0b4906490b960a16486b140b1b351b05161b0))).map Grid.toRows)
private def box23072_11_gram37_run0 : Option (Grid 12) := box23072_11_gram37_run0Rows.map Grid.ofRows
private theorem box23072_11_gram37_run0_eq : (box23072_11_gram36_left.bind (run row23072Orientation.signs 32 0xb983984384b1b48143814351b490984084ba81baa1b843a5a1b48053a8b1a5b184b154b180b140b1b4a1b49081baa3b8a1b8a164a8b140b1a861846161b0b4906490b960a16486b140b1b351b05161b0)) = box23072_11_gram37_run0 := by decide +kernel

private def box23072_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram37_run0.bind (run row23072Orientation.signs 8 0xb983984384b1b48143814351b4909840))).map Grid.toRows)
private def box23072_11_gram37_run32 : Option (Grid 12) := box23072_11_gram37_run32Rows.map Grid.ofRows
private theorem box23072_11_gram37_run32_eq : (box23072_11_gram37_run0.bind (run row23072Orientation.signs 8 0xb983984384b1b48143814351b4909840)) = box23072_11_gram37_run32 := by decide +kernel

private theorem box23072_11_gram37_run : box23072_11_gram36_left.bind (run row23072Orientation.signs 40 0xb983984384b1b48143814351b490984084ba81baa1b843a5a1b48053a8b1a5b184b154b180b140b1b4a1b49081baa3b8a1b8a164a8b140b1a861846161b0b4906490b960a16486b140b1b351b05161b0) = box23072_11_gram37_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0xb983984384b1b48143814351b490984084ba81baa1b843a5a1b48053a8b1a5b184b154b180b140b1b4a1b49081baa3b8a1b8a164a8b140b1a861846161b0b4906490b960a16486b140b1b351b05161b0 box23072_11_gram37_run0_eq (box23072_11_gram37_run32_eq)

def box23072_11_gram37 : Tree 12 := .close 40 0xb983984384b1b48143814351b490984084ba81baa1b843a5a1b48053a8b1a5b184b154b180b140b1b4a1b49081baa3b8a1b8a164a8b140b1a861846161b0b4906490b960a16486b140b1b351b05161b0
private theorem box23072_11_gram37_checked : box23072_11_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram37_run (by decide +kernel)

private def box23072_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram36_right.bind (run row23072Orientation.signs 32 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3a153a132a5b154b140b1a861a3b8a164a253a132a8614351a3b061b0b4906490b960b460a3b8a5b3a2b386b1a5b185b154b1a0b140b1a861b351b251b05161b0))).map Grid.toRows)
private def box23072_11_gram38_run0 : Option (Grid 12) := box23072_11_gram38_run0Rows.map Grid.ofRows
private theorem box23072_11_gram38_run0_eq : (box23072_11_gram36_right.bind (run row23072Orientation.signs 32 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3a153a132a5b154b140b1a861a3b8a164a253a132a8614351a3b061b0b4906490b960b460a3b8a5b3a2b386b1a5b185b154b1a0b140b1a861b351b251b05161b0)) = box23072_11_gram38_run0 := by decide +kernel

private def box23072_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram38_run0.bind (run row23072Orientation.signs 25 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3))).map Grid.toRows)
private def box23072_11_gram38_run32 : Option (Grid 12) := box23072_11_gram38_run32Rows.map Grid.ofRows
private theorem box23072_11_gram38_run32_eq : (box23072_11_gram38_run0.bind (run row23072Orientation.signs 25 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3)) = box23072_11_gram38_run32 := by decide +kernel

private theorem box23072_11_gram38_run : box23072_11_gram36_right.bind (run row23072Orientation.signs 57 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3a153a132a5b154b140b1a861a3b8a164a253a132a8614351a3b061b0b4906490b960b460a3b8a5b3a2b386b1a5b185b154b1a0b140b1a861b351b251b05161b0) = box23072_11_gram38_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3a153a132a5b154b140b1a861a3b8a164a253a132a8614351a3b061b0b4906490b960b460a3b8a5b3a2b386b1a5b185b154b1a0b140b1a861b351b251b05161b0 box23072_11_gram38_run0_eq (box23072_11_gram38_run32_eq)

def box23072_11_gram38 : Tree 12 := .close 57 0x53a7738585b4a354a5b184b154b1b481435184ba43a5a1b484b154b1b4a1b490a1b4845354b140b1b4a1b490a1b843a5a5b3a153a132a5b154b140b1a861a3b8a164a253a132a8614351a3b061b0b4906490b960b460a3b8a5b3a2b386b1a5b185b154b1a0b140b1a861b351b251b05161b0
private theorem box23072_11_gram38_checked : box23072_11_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram38_run (by decide +kernel)

def box23072_11_gram36 : Tree 12 := .split 19 0xa3b8a8613210a164a064a1948493435143b091b061b0b490b96061b598b3b351b05121505310 1 11 (98260669822041) box23072_11_gram37 box23072_11_gram38
private theorem box23072_11_gram36_checked : box23072_11_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram36_run box23072_11_gram36_left_eq box23072_11_gram36_right_eq box23072_11_gram37_checked box23072_11_gram38_checked

def box23072_11_gram32 : Tree 12 := .split 7 0xa19454b191b0b490b960b460b051 0 5 (197479361566427) box23072_11_gram33 box23072_11_gram36
private theorem box23072_11_gram32_checked : box23072_11_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram32_run box23072_11_gram32_left_eq box23072_11_gram32_right_eq box23072_11_gram33_checked box23072_11_gram36_checked

private def box23072_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram31_right.bind (run row23072Orientation.signs 6 0x61b586b1651061b061b5b051))).map Grid.toRows)
private def box23072_11_gram39_run0 : Option (Grid 12) := box23072_11_gram39_run0Rows.map Grid.ofRows
private theorem box23072_11_gram39_run0_eq : (box23072_11_gram31_right.bind (run row23072Orientation.signs 6 0x61b586b1651061b061b5b051)) = box23072_11_gram39_run0 := by decide +kernel

private theorem box23072_11_gram39_run : box23072_11_gram31_right.bind (run row23072Orientation.signs 6 0x61b586b1651061b061b5b051) = box23072_11_gram39_run0 :=
  box23072_11_gram39_run0_eq

private def box23072_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram39_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23072_11_gram39_left : Option (Grid 12) := box23072_11_gram39_leftRows.map Grid.ofRows
private theorem box23072_11_gram39_left_eq : splitChild? row23072Orientation.signs box23072_11_gram39_run0 0 0 0 5 (197479361566427) false = box23072_11_gram39_left := by decide +kernel

private def box23072_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram39_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23072_11_gram39_right : Option (Grid 12) := box23072_11_gram39_rightRows.map Grid.ofRows
private theorem box23072_11_gram39_right_eq : splitChild? row23072Orientation.signs box23072_11_gram39_run0 0 0 0 5 (197479361566427) true = box23072_11_gram39_right := by decide +kernel

private def box23072_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram39_left.bind (run row23072Orientation.signs 32 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8716476a2a8617461a2614061b490649074ba71baa16486b1b781406161b0b4906490b960b72071203210705376a260527032b261a261b351b051325021505310))).map Grid.toRows)
private def box23072_11_gram40_run0 : Option (Grid 12) := box23072_11_gram40_run0Rows.map Grid.ofRows
private theorem box23072_11_gram40_run0_eq : (box23072_11_gram39_left.bind (run row23072Orientation.signs 32 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8716476a2a8617461a2614061b490649074ba71baa16486b1b781406161b0b4906490b960b72071203210705376a260527032b261a261b351b051325021505310)) = box23072_11_gram40_run0 := by decide +kernel

private def box23072_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram40_run0.bind (run row23072Orientation.signs 32 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8))).map Grid.toRows)
private def box23072_11_gram40_run32 : Option (Grid 12) := box23072_11_gram40_run32Rows.map Grid.ofRows
private theorem box23072_11_gram40_run32_eq : (box23072_11_gram40_run0.bind (run row23072Orientation.signs 32 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8)) = box23072_11_gram40_run32 := by decide +kernel

private def box23072_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram40_run32.bind (run row23072Orientation.signs 27 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a8617461))).map Grid.toRows)
private def box23072_11_gram40_run64 : Option (Grid 12) := box23072_11_gram40_run64Rows.map Grid.ofRows
private theorem box23072_11_gram40_run64_eq : (box23072_11_gram40_run32.bind (run row23072Orientation.signs 27 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a8617461)) = box23072_11_gram40_run64 := by decide +kernel

private theorem box23072_11_gram40_run : box23072_11_gram39_left.bind (run row23072Orientation.signs 91 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8716476a2a8617461a2614061b490649074ba71baa16486b1b781406161b0b4906490b960b72071203210705376a260527032b261a261b351b051325021505310) = box23072_11_gram40_run64 :=
  run_from_eq row23072Orientation.signs 32 59 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8716476a2a8617461a2614061b490649074ba71baa16486b1b781406161b0b4906490b960b72071203210705376a260527032b261a261b351b051325021505310 box23072_11_gram40_run0_eq (run_from_eq row23072Orientation.signs 32 27 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8 box23072_11_gram40_run32_eq (box23072_11_gram40_run64_eq))

private def box23072_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram40_run64 0 0 1 11 (109455238963109) false).map Grid.toRows)
private def box23072_11_gram40_left : Option (Grid 12) := box23072_11_gram40_leftRows.map Grid.ofRows
private theorem box23072_11_gram40_left_eq : splitChild? row23072Orientation.signs box23072_11_gram40_run64 0 0 1 11 (109455238963109) false = box23072_11_gram40_left := by decide +kernel

private def box23072_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram40_run64 0 0 1 11 (109455238963109) true).map Grid.toRows)
private def box23072_11_gram40_right : Option (Grid 12) := box23072_11_gram40_rightRows.map Grid.ofRows
private theorem box23072_11_gram40_right_eq : splitChild? row23072Orientation.signs box23072_11_gram40_run64 0 0 1 11 (109455238963109) true = box23072_11_gram40_right := by decide +kernel

private def box23072_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram40_left.bind (run row23072Orientation.signs 32 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0b49074baa1b571a4a164a07240b1b4a174617621a6b061b0b4906490b96074baa1b8b7a8a587a28761b5a253a072a8b1a5b185b1a0b140b1b4a1b781a351b051))).map Grid.toRows)
private def box23072_11_gram41_run0 : Option (Grid 12) := box23072_11_gram41_run0Rows.map Grid.ofRows
private theorem box23072_11_gram41_run0_eq : (box23072_11_gram40_left.bind (run row23072Orientation.signs 32 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0b49074baa1b571a4a164a07240b1b4a174617621a6b061b0b4906490b96074baa1b8b7a8a587a28761b5a253a072a8b1a5b185b1a0b140b1b4a1b781a351b051)) = box23072_11_gram41_run0 := by decide +kernel

private def box23072_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram41_run0.bind (run row23072Orientation.signs 10 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0))).map Grid.toRows)
private def box23072_11_gram41_run32 : Option (Grid 12) := box23072_11_gram41_run32Rows.map Grid.ofRows
private theorem box23072_11_gram41_run32_eq : (box23072_11_gram41_run0.bind (run row23072Orientation.signs 10 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0)) = box23072_11_gram41_run32 := by decide +kernel

private theorem box23072_11_gram41_run : box23072_11_gram40_left.bind (run row23072Orientation.signs 42 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0b49074baa1b571a4a164a07240b1b4a174617621a6b061b0b4906490b96074baa1b8b7a8a587a28761b5a253a072a8b1a5b185b1a0b140b1b4a1b781a351b051) = box23072_11_gram41_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0b49074baa1b571a4a164a07240b1b4a174617621a6b061b0b4906490b96074baa1b8b7a8a587a28761b5a253a072a8b1a5b185b1a0b140b1b4a1b781a351b051 box23072_11_gram41_run0_eq (box23072_11_gram41_run32_eq)

def box23072_11_gram41 : Tree 12 := .close 42 0x41baa187a87575a471a4a5b174b154b1b7a1b4a0b49074baa1b571a4a164a07240b1b4a174617621a6b061b0b4906490b96074baa1b8b7a8a587a28761b5a253a072a8b1a5b185b1a0b140b1b4a1b781a351b051
private theorem box23072_11_gram41_checked : box23072_11_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram41_run (by decide +kernel)

private def box23072_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram40_right.bind (run row23072Orientation.signs 32 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1b4a17461b751a3517621a6b061b0b4906490b96074ba71ba82a7a587a1b561b5a375b7a4a253a0726052a8b1a5b165b1a0b1b4a174614061b751b051762161b0))).map Grid.toRows)
private def box23072_11_gram42_run0 : Option (Grid 12) := box23072_11_gram42_run0Rows.map Grid.ofRows
private theorem box23072_11_gram42_run0_eq : (box23072_11_gram40_right.bind (run row23072Orientation.signs 32 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1b4a17461b751a3517621a6b061b0b4906490b96074ba71ba82a7a587a1b561b5a375b7a4a253a0726052a8b1a5b165b1a0b1b4a174614061b751b051762161b0)) = box23072_11_gram42_run0 := by decide +kernel

private def box23072_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram42_run0.bind (run row23072Orientation.signs 18 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1))).map Grid.toRows)
private def box23072_11_gram42_run32 : Option (Grid 12) := box23072_11_gram42_run32Rows.map Grid.ofRows
private theorem box23072_11_gram42_run32_eq : (box23072_11_gram42_run0.bind (run row23072Orientation.signs 18 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1)) = box23072_11_gram42_run32 := by decide +kernel

private theorem box23072_11_gram42_run : box23072_11_gram40_right.bind (run row23072Orientation.signs 50 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1b4a17461b751a3517621a6b061b0b4906490b96074ba71ba82a7a587a1b561b5a375b7a4a253a0726052a8b1a5b165b1a0b1b4a174614061b751b051762161b0) = box23072_11_gram42_run32 :=
  run_from_eq row23072Orientation.signs 32 18 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1b4a17461b751a3517621a6b061b0b4906490b96074ba71ba82a7a587a1b561b5a375b7a4a253a0726052a8b1a5b165b1a0b1b4a174614061b751b051762161b0 box23072_11_gram42_run0_eq (box23072_11_gram42_run32_eq)

def box23072_11_gram42 : Tree 12 := .close 50 0x60a4a07240b1b4a1a271a261a6b071baa187b7a471a4a164a253a07260528132a5b165b1b4a17461b751a3517621a6b061b0b4906490b96074ba71ba82a7a587a1b561b5a375b7a4a253a0726052a8b1a5b165b1a0b1b4a174614061b751b051762161b0
private theorem box23072_11_gram42_checked : box23072_11_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram42_run (by decide +kernel)

def box23072_11_gram40 : Tree 12 := .split 91 0x82a7a287a18771a4a253a5b17461a351762182a7a18771a474617621a1b571a4a253a587a18771a4a8b1a5b1a871a18771a4a86174617621a3b0a18771a4a16474617621649074baa18771a4746140617621b490a187a1647164867174617621649074ba71647461a06140617621b490649074baa3b8716476a2a8617461a2614061b490649074ba71baa16486b1b781406161b0b4906490b960b72071203210705376a260527032b261a261b351b051325021505310 1 11 (109455238963109) box23072_11_gram41 box23072_11_gram42
private theorem box23072_11_gram40_checked : box23072_11_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram40_run box23072_11_gram40_left_eq box23072_11_gram40_right_eq box23072_11_gram41_checked box23072_11_gram42_checked

private def box23072_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram39_right.bind (run row23072Orientation.signs 19 0xa8617120a16421537032867171203210a194a064215391b0b96032107032b051325021505310))).map Grid.toRows)
private def box23072_11_gram43_run0 : Option (Grid 12) := box23072_11_gram43_run0Rows.map Grid.ofRows
private theorem box23072_11_gram43_run0_eq : (box23072_11_gram39_right.bind (run row23072Orientation.signs 19 0xa8617120a16421537032867171203210a194a064215391b0b96032107032b051325021505310)) = box23072_11_gram43_run0 := by decide +kernel

private theorem box23072_11_gram43_run : box23072_11_gram39_right.bind (run row23072Orientation.signs 19 0xa8617120a16421537032867171203210a194a064215391b0b96032107032b051325021505310) = box23072_11_gram43_run0 :=
  box23072_11_gram43_run0_eq

private def box23072_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram43_run0 0 0 1 11 (109455238963109) false).map Grid.toRows)
private def box23072_11_gram43_left : Option (Grid 12) := box23072_11_gram43_leftRows.map Grid.ofRows
private theorem box23072_11_gram43_left_eq : splitChild? row23072Orientation.signs box23072_11_gram43_run0 0 0 1 11 (109455238963109) false = box23072_11_gram43_left := by decide +kernel

private def box23072_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram43_run0 0 0 1 11 (109455238963109) true).map Grid.toRows)
private def box23072_11_gram43_right : Option (Grid 12) := box23072_11_gram43_rightRows.map Grid.ofRows
private theorem box23072_11_gram43_right_eq : splitChild? row23072Orientation.signs box23072_11_gram43_run0 0 0 1 11 (109455238963109) true = box23072_11_gram43_right := by decide +kernel

private def box23072_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram43_left.bind (run row23072Orientation.signs 32 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b17461b4906490b460a164a253a15376a2a5b140b1a1b0b4906490b46074baa964a164a5b3a0b340b1a3b061b0b490b960b460a3b861b585b1a0b1b781b351b051))).map Grid.toRows)
private def box23072_11_gram44_run0 : Option (Grid 12) := box23072_11_gram44_run0Rows.map Grid.ofRows
private theorem box23072_11_gram44_run0_eq : (box23072_11_gram43_left.bind (run row23072Orientation.signs 32 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b17461b4906490b460a164a253a15376a2a5b140b1a1b0b4906490b46074baa964a164a5b3a0b340b1a3b061b0b490b960b460a3b861b585b1a0b1b781b351b051)) = box23072_11_gram44_run0 := by decide +kernel

private def box23072_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram44_run0.bind (run row23072Orientation.signs 14 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b1))).map Grid.toRows)
private def box23072_11_gram44_run32 : Option (Grid 12) := box23072_11_gram44_run32Rows.map Grid.ofRows
private theorem box23072_11_gram44_run32_eq : (box23072_11_gram44_run0.bind (run row23072Orientation.signs 14 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b1)) = box23072_11_gram44_run32 := by decide +kernel

private theorem box23072_11_gram44_run : box23072_11_gram43_left.bind (run row23072Orientation.signs 46 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b17461b4906490b460a164a253a15376a2a5b140b1a1b0b4906490b46074baa964a164a5b3a0b340b1a3b061b0b490b960b460a3b861b585b1a0b1b781b351b051) = box23072_11_gram44_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b17461b4906490b460a164a253a15376a2a5b140b1a1b0b4906490b46074baa964a164a5b3a0b340b1a3b061b0b490b960b460a3b861b585b1a0b1b781b351b051 box23072_11_gram44_run0_eq (box23072_11_gram44_run32_eq)

private def box23072_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram44_run32 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box23072_11_gram44_left : Option (Grid 12) := box23072_11_gram44_leftRows.map Grid.ofRows
private theorem box23072_11_gram44_left_eq : splitChild? row23072Orientation.signs box23072_11_gram44_run32 0 0 0 5 (202850237794067) false = box23072_11_gram44_left := by decide +kernel

private def box23072_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram44_run32 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box23072_11_gram44_right : Option (Grid 12) := box23072_11_gram44_rightRows.map Grid.ofRows
private theorem box23072_11_gram44_right_eq : splitChild? row23072Orientation.signs box23072_11_gram44_run32 0 0 0 5 (202850237794067) true = box23072_11_gram44_right := by decide +kernel

private def box23072_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram44_left.bind (run row23072Orientation.signs 32 0xb1a4a132a271b49071baa187b7a471a4a164a2b340b1b78174617621a6b0a3b061b0b4a0b4906490b96071203210a3b871a4a0b3a25381536052a1327032a2b1a0b140b17461b351b251b0517621325021505310))).map Grid.toRows)
private def box23072_11_gram45_run0 : Option (Grid 12) := box23072_11_gram45_run0Rows.map Grid.ofRows
private theorem box23072_11_gram45_run0_eq : (box23072_11_gram44_left.bind (run row23072Orientation.signs 32 0xb1a4a132a271b49071baa187b7a471a4a164a2b340b1b78174617621a6b0a3b061b0b4a0b4906490b96071203210a3b871a4a0b3a25381536052a1327032a2b1a0b140b17461b351b251b0517621325021505310)) = box23072_11_gram45_run0 := by decide +kernel

private def box23072_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram45_run0.bind (run row23072Orientation.signs 10 0xb1a4a132a271b49071baa187b7a471a4a164a2b3))).map Grid.toRows)
private def box23072_11_gram45_run32 : Option (Grid 12) := box23072_11_gram45_run32Rows.map Grid.ofRows
private theorem box23072_11_gram45_run32_eq : (box23072_11_gram45_run0.bind (run row23072Orientation.signs 10 0xb1a4a132a271b49071baa187b7a471a4a164a2b3)) = box23072_11_gram45_run32 := by decide +kernel

private theorem box23072_11_gram45_run : box23072_11_gram44_left.bind (run row23072Orientation.signs 42 0xb1a4a132a271b49071baa187b7a471a4a164a2b340b1b78174617621a6b0a3b061b0b4a0b4906490b96071203210a3b871a4a0b3a25381536052a1327032a2b1a0b140b17461b351b251b0517621325021505310) = box23072_11_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xb1a4a132a271b49071baa187b7a471a4a164a2b340b1b78174617621a6b0a3b061b0b4a0b4906490b96071203210a3b871a4a0b3a25381536052a1327032a2b1a0b140b17461b351b251b0517621325021505310 box23072_11_gram45_run0_eq (box23072_11_gram45_run32_eq)

def box23072_11_gram45 : Tree 12 := .close 42 0xb1a4a132a271b49071baa187b7a471a4a164a2b340b1b78174617621a6b0a3b061b0b4a0b4906490b96071203210a3b871a4a0b3a25381536052a1327032a2b1a0b140b17461b351b251b0517621325021505310
private theorem box23072_11_gram45_checked : box23072_11_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram45_run (by decide +kernel)

private def box23072_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram44_right.bind (run row23072Orientation.signs 32 0xa53232a1a271a531a23171baa1b8b7a4a194a9b3b9a38153b781a86174617621a3b091b061b0b4a0b960a9407120a3b885b3a2b3a0b3a15381537032a0b140b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_11_gram46_run0 : Option (Grid 12) := box23072_11_gram46_run0Rows.map Grid.ofRows
private theorem box23072_11_gram46_run0_eq : (box23072_11_gram44_right.bind (run row23072Orientation.signs 32 0xa53232a1a271a531a23171baa1b8b7a4a194a9b3b9a38153b781a86174617621a3b091b061b0b4a0b960a9407120a3b885b3a2b3a0b3a15381537032a0b140b1b351b251b051325021505310)) = box23072_11_gram46_run0 := by decide +kernel

private def box23072_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram46_run0.bind (run row23072Orientation.signs 6 0xa53232a1a271a531a23171ba))).map Grid.toRows)
private def box23072_11_gram46_run32 : Option (Grid 12) := box23072_11_gram46_run32Rows.map Grid.ofRows
private theorem box23072_11_gram46_run32_eq : (box23072_11_gram46_run0.bind (run row23072Orientation.signs 6 0xa53232a1a271a531a23171ba)) = box23072_11_gram46_run32 := by decide +kernel

private theorem box23072_11_gram46_run : box23072_11_gram44_right.bind (run row23072Orientation.signs 38 0xa53232a1a271a531a23171baa1b8b7a4a194a9b3b9a38153b781a86174617621a3b091b061b0b4a0b960a9407120a3b885b3a2b3a0b3a15381537032a0b140b1b351b251b051325021505310) = box23072_11_gram46_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xa53232a1a271a531a23171baa1b8b7a4a194a9b3b9a38153b781a86174617621a3b091b061b0b4a0b960a9407120a3b885b3a2b3a0b3a15381537032a0b140b1b351b251b051325021505310 box23072_11_gram46_run0_eq (box23072_11_gram46_run32_eq)

def box23072_11_gram46 : Tree 12 := .close 38 0xa53232a1a271a531a23171baa1b8b7a4a194a9b3b9a38153b781a86174617621a3b091b061b0b4a0b960a9407120a3b885b3a2b3a0b3a15381537032a0b140b1b351b251b051325021505310
private theorem box23072_11_gram46_checked : box23072_11_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram46_run (by decide +kernel)

def box23072_11_gram44 : Tree 12 := .split 46 0x71a47461a861a3b0b490b46074ba71a4a164a15376a2a5b1a0b140b17461b4906490b460a164a253a15376a2a5b140b1a1b0b4906490b46074baa964a164a5b3a0b340b1a3b061b0b490b960b460a3b861b585b1a0b1b781b351b051 0 5 (202850237794067) box23072_11_gram45 box23072_11_gram46
private theorem box23072_11_gram44_checked : box23072_11_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram44_run box23072_11_gram44_left_eq box23072_11_gram44_right_eq box23072_11_gram45_checked box23072_11_gram46_checked

private def box23072_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram43_right.bind (run row23072Orientation.signs 32 0x716474617621a1877164762171647621b490649074baa164716440b17461b4906490b46074ba76a240b161b0b490b960b460a3b861b5b781a861a2614061b351b05161b0))).map Grid.toRows)
private def box23072_11_gram47_run0 : Option (Grid 12) := box23072_11_gram47_run0Rows.map Grid.ofRows
private theorem box23072_11_gram47_run0_eq : (box23072_11_gram43_right.bind (run row23072Orientation.signs 32 0x716474617621a1877164762171647621b490649074baa164716440b17461b4906490b46074ba76a240b161b0b490b960b460a3b861b5b781a861a2614061b351b05161b0)) = box23072_11_gram47_run0 := by decide +kernel

private def box23072_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram47_run0.bind (run row23072Orientation.signs 2 0x71647461))).map Grid.toRows)
private def box23072_11_gram47_run32 : Option (Grid 12) := box23072_11_gram47_run32Rows.map Grid.ofRows
private theorem box23072_11_gram47_run32_eq : (box23072_11_gram47_run0.bind (run row23072Orientation.signs 2 0x71647461)) = box23072_11_gram47_run32 := by decide +kernel

private theorem box23072_11_gram47_run : box23072_11_gram43_right.bind (run row23072Orientation.signs 34 0x716474617621a1877164762171647621b490649074baa164716440b17461b4906490b46074ba76a240b161b0b490b960b460a3b861b5b781a861a2614061b351b05161b0) = box23072_11_gram47_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0x716474617621a1877164762171647621b490649074baa164716440b17461b4906490b46074ba76a240b161b0b490b960b460a3b861b5b781a861a2614061b351b05161b0 box23072_11_gram47_run0_eq (box23072_11_gram47_run32_eq)

private def box23072_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram47_run32 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box23072_11_gram47_left : Option (Grid 12) := box23072_11_gram47_leftRows.map Grid.ofRows
private theorem box23072_11_gram47_left_eq : splitChild? row23072Orientation.signs box23072_11_gram47_run32 0 0 0 5 (202850237794067) false = box23072_11_gram47_left := by decide +kernel

private def box23072_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram47_run32 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box23072_11_gram47_right : Option (Grid 12) := box23072_11_gram47_rightRows.map Grid.ofRows
private theorem box23072_11_gram47_right_eq : splitChild? row23072Orientation.signs box23072_11_gram47_run32 0 0 0 5 (202850237794067) true = box23072_11_gram47_right := by decide +kernel

private def box23072_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram47_left.bind (run row23072Orientation.signs 32 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b142b140b17461b7217621a3b061b0b4a0b4906490b9607120321074baa3b8a1877164a5b385b3a0b365b26052a0b140b174617061b351b251b051762121505310))).map Grid.toRows)
private def box23072_11_gram48_run0 : Option (Grid 12) := box23072_11_gram48_run0Rows.map Grid.ofRows
private theorem box23072_11_gram48_run0_eq : (box23072_11_gram47_left.bind (run row23072Orientation.signs 32 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b142b140b17461b7217621a3b061b0b4a0b4906490b9607120321074baa3b8a1877164a5b385b3a0b365b26052a0b140b174617061b351b251b051762121505310)) = box23072_11_gram48_run0 := by decide +kernel

private def box23072_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram48_run0.bind (run row23072Orientation.signs 30 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b1))).map Grid.toRows)
private def box23072_11_gram48_run32 : Option (Grid 12) := box23072_11_gram48_run32Rows.map Grid.ofRows
private theorem box23072_11_gram48_run32_eq : (box23072_11_gram48_run0.bind (run row23072Orientation.signs 30 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b1)) = box23072_11_gram48_run32 := by decide +kernel

private theorem box23072_11_gram48_run : box23072_11_gram47_left.bind (run row23072Orientation.signs 62 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b142b140b17461b7217621a3b061b0b4a0b4906490b9607120321074baa3b8a1877164a5b385b3a0b365b26052a0b140b174617061b351b251b051762121505310) = box23072_11_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 30 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b142b140b17461b7217621a3b061b0b4a0b4906490b9607120321074baa3b8a1877164a5b385b3a0b365b26052a0b140b174617061b351b251b051762121505310 box23072_11_gram48_run0_eq (box23072_11_gram48_run32_eq)

def box23072_11_gram48 : Tree 12 := .close 62 0x21a7a18771b5b7a4a274a1647164a253a5b1b4a174617621a6b061b0b4906490b96074ba71ba42a7a187b7a471a4a164a0b3a253a15381536052a5b142b140b17461b7217621a3b061b0b4a0b4906490b9607120321074baa3b8a1877164a5b385b3a0b365b26052a0b140b174617061b351b251b051762121505310
private theorem box23072_11_gram48_checked : box23072_11_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram48_run (by decide +kernel)

private def box23072_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram47_right.bind (run row23072Orientation.signs 32 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940a18771a4a194a9b3a5b3a0b38153a13240b17461a3b091b0b4a0b490b9607120321074baa3b885b3a2b3a0b3b753a2b1a0b17061b351b251b051762121505310))).map Grid.toRows)
private def box23072_11_gram49_run0 : Option (Grid 12) := box23072_11_gram49_run0Rows.map Grid.ofRows
private theorem box23072_11_gram49_run0_eq : (box23072_11_gram47_right.bind (run row23072Orientation.signs 32 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940a18771a4a194a9b3a5b3a0b38153a13240b17461a3b091b0b4a0b490b9607120321074baa3b885b3a2b3a0b3b753a2b1a0b17061b351b251b051762121505310)) = box23072_11_gram49_run0 := by decide +kernel

private def box23072_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram49_run0.bind (run row23072Orientation.signs 12 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940))).map Grid.toRows)
private def box23072_11_gram49_run32 : Option (Grid 12) := box23072_11_gram49_run32Rows.map Grid.ofRows
private theorem box23072_11_gram49_run32_eq : (box23072_11_gram49_run0.bind (run row23072Orientation.signs 12 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940)) = box23072_11_gram49_run32 := by decide +kernel

private theorem box23072_11_gram49_run : box23072_11_gram47_right.bind (run row23072Orientation.signs 44 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940a18771a4a194a9b3a5b3a0b38153a13240b17461a3b091b0b4a0b490b9607120321074baa3b885b3a2b3a0b3b753a2b1a0b17061b351b251b051762121505310) = box23072_11_gram49_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940a18771a4a194a9b3a5b3a0b38153a13240b17461a3b091b0b4a0b490b9607120321074baa3b885b3a2b3a0b3b753a2b1a0b17061b351b251b051762121505310 box23072_11_gram49_run0_eq (box23072_11_gram49_run32_eq)

def box23072_11_gram49 : Tree 12 := .close 44 0xa094a9b3b9a390a3a07240b1b4a1a271a351a531a231a940a18771a4a194a9b3a5b3a0b38153a13240b17461a3b091b0b4a0b490b9607120321074baa3b885b3a2b3a0b3b753a2b1a0b17061b351b251b051762121505310
private theorem box23072_11_gram49_checked : box23072_11_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram49_run (by decide +kernel)

def box23072_11_gram47 : Tree 12 := .split 34 0x716474617621a1877164762171647621b490649074baa164716440b17461b4906490b46074ba76a240b161b0b490b960b460a3b861b5b781a861a2614061b351b05161b0 0 5 (202850237794067) box23072_11_gram48 box23072_11_gram49
private theorem box23072_11_gram47_checked : box23072_11_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram47_run box23072_11_gram47_left_eq box23072_11_gram47_right_eq box23072_11_gram48_checked box23072_11_gram49_checked

def box23072_11_gram43 : Tree 12 := .split 19 0xa8617120a16421537032867171203210a194a064215391b0b96032107032b051325021505310 1 11 (109455238963109) box23072_11_gram44 box23072_11_gram47
private theorem box23072_11_gram43_checked : box23072_11_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram43_run box23072_11_gram43_left_eq box23072_11_gram43_right_eq box23072_11_gram44_checked box23072_11_gram47_checked

def box23072_11_gram39 : Tree 12 := .split 6 0x61b586b1651061b061b5b051 0 5 (197479361566427) box23072_11_gram40 box23072_11_gram43
private theorem box23072_11_gram39_checked : box23072_11_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram39_run box23072_11_gram39_left_eq box23072_11_gram39_right_eq box23072_11_gram40_checked box23072_11_gram43_checked

def box23072_11_gram31 : Tree 12 := .split 2 0x73855310 1 11 (103857954392575) box23072_11_gram32 box23072_11_gram39
theorem box23072_11_gram31_checked : box23072_11_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram31_run box23072_11_gram31_left_eq box23072_11_gram31_right_eq box23072_11_gram32_checked box23072_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
