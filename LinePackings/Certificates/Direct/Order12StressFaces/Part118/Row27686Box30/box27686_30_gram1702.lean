module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1690_right.bind (run row27686Orientation.signs 5 0x97839830807387a18173))).map Grid.toRows)
private def box27686_30_gram1702_run0 : Option (Grid 12) := box27686_30_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1702_run0_eq : (box27686_30_gram1690_right.bind (run row27686Orientation.signs 5 0x97839830807387a18173)) = box27686_30_gram1702_run0 := by decide +kernel

private theorem box27686_30_gram1702_run : box27686_30_gram1690_right.bind (run row27686Orientation.signs 5 0x97839830807387a18173) = box27686_30_gram1702_run0 :=
  box27686_30_gram1702_run0_eq

private def box27686_30_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1702_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1702_left : Option (Grid 12) := box27686_30_gram1702_leftRows.map Grid.ofRows
private theorem box27686_30_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1702_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1702_left := by decide +kernel

private def box27686_30_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1702_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1702_right : Option (Grid 12) := box27686_30_gram1702_rightRows.map Grid.ofRows
private theorem box27686_30_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1702_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1702_right := by decide +kernel

private def box27686_30_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1702_left.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a140818471a2719840b39864a5917481939783817321738073984387a184a15471437140318490327084a743a79174a983a2738173a073807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram1703_run0 : Option (Grid 12) := box27686_30_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1703_run0_eq : (box27686_30_gram1702_left.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a140818471a2719840b39864a5917481939783817321738073984387a184a15471437140318490327084a743a79174a983a2738173a073807387a175a1a471a3717031)) = box27686_30_gram1703_run0 := by decide +kernel

private def box27686_30_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1703_run0.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a14081))).map Grid.toRows)
private def box27686_30_gram1703_run32 : Option (Grid 12) := box27686_30_gram1703_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1703_run32_eq : (box27686_30_gram1703_run0.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a14081)) = box27686_30_gram1703_run32 := by decide +kernel

private def box27686_30_gram1703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1703_run32.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198))).map Grid.toRows)
private def box27686_30_gram1703_run64 : Option (Grid 12) := box27686_30_gram1703_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1703_run64_eq : (box27686_30_gram1703_run32.bind (run row27686Orientation.signs 32 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198)) = box27686_30_gram1703_run64 := by decide +kernel

private def box27686_30_gram1703_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1703_run64.bind (run row27686Orientation.signs 23 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b2814081))).map Grid.toRows)
private def box27686_30_gram1703_run96 : Option (Grid 12) := box27686_30_gram1703_run96Rows.map Grid.ofRows
private theorem box27686_30_gram1703_run96_eq : (box27686_30_gram1703_run64.bind (run row27686Orientation.signs 23 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b2814081)) = box27686_30_gram1703_run96 := by decide +kernel

private theorem box27686_30_gram1703_run : box27686_30_gram1702_left.bind (run row27686Orientation.signs 119 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a140818471a2719840b39864a5917481939783817321738073984387a184a15471437140318490327084a743a79174a983a2738173a073807387a175a1a471a3717031) = box27686_30_gram1703_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a140818471a2719840b39864a5917481939783817321738073984387a184a15471437140318490327084a743a79174a983a2738173a073807387a175a1a471a3717031 box27686_30_gram1703_run0_eq (run_from_eq row27686Orientation.signs 32 55 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a14081 box27686_30_gram1703_run32_eq (run_from_eq row27686Orientation.signs 32 23 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198 box27686_30_gram1703_run64_eq (box27686_30_gram1703_run96_eq)))

def box27686_30_gram1703 : Tree 12 := .close 119 0xb094b072b781b4817081408184719031b480b180b198b098b197917481939783918381738073b06287a1b28140818471827187319840b198b297b1976084917481939783918382738173217380736472607287a1b78170814081847197418731903192a042a0849032709840b198b197917481939783b18391838173807387a1b781a081708140818471a94197418731903184909840b3989174b793b19381939783b18391838173807387a140818471a2719840b39864a5917481939783817321738073984387a184a15471437140318490327084a743a79174a983a2738173a073807387a175a1a471a3717031
private theorem box27686_30_gram1703_checked : box27686_30_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1702_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1703_run (by decide +kernel)

private def box27686_30_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1702_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_30_gram1704_run0 : Option (Grid 12) := box27686_30_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1704_run0_eq : (box27686_30_gram1702_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_30_gram1704_run0 := by decide +kernel

private theorem box27686_30_gram1704_run : box27686_30_gram1702_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_30_gram1704_run0 :=
  box27686_30_gram1704_run0_eq

private def box27686_30_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1704_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram1704_left : Option (Grid 12) := box27686_30_gram1704_leftRows.map Grid.ofRows
private theorem box27686_30_gram1704_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1704_run0 0 0 3 7 (98063949202180) false = box27686_30_gram1704_left := by decide +kernel

private def box27686_30_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1704_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram1704_right : Option (Grid 12) := box27686_30_gram1704_rightRows.map Grid.ofRows
private theorem box27686_30_gram1704_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1704_run0 0 0 3 7 (98063949202180) true = box27686_30_gram1704_right := by decide +kernel

private def box27686_30_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1704_left.bind (run row27686Orientation.signs 8 0x32705073765363726072537170313270))).map Grid.toRows)
private def box27686_30_gram1705_run0 : Option (Grid 12) := box27686_30_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1705_run0_eq : (box27686_30_gram1704_left.bind (run row27686Orientation.signs 8 0x32705073765363726072537170313270)) = box27686_30_gram1705_run0 := by decide +kernel

private theorem box27686_30_gram1705_run : box27686_30_gram1704_left.bind (run row27686Orientation.signs 8 0x32705073765363726072537170313270) = box27686_30_gram1705_run0 :=
  box27686_30_gram1705_run0_eq

private def box27686_30_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1705_run0 0 0 1 10 (69172133647245) false).map Grid.toRows)
private def box27686_30_gram1705_left : Option (Grid 12) := box27686_30_gram1705_leftRows.map Grid.ofRows
private theorem box27686_30_gram1705_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1705_run0 0 0 1 10 (69172133647245) false = box27686_30_gram1705_left := by decide +kernel

private def box27686_30_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1705_run0 0 0 1 10 (69172133647245) true).map Grid.toRows)
private def box27686_30_gram1705_right : Option (Grid 12) := box27686_30_gram1705_rightRows.map Grid.ofRows
private theorem box27686_30_gram1705_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1705_run0 0 0 1 10 (69172133647245) true = box27686_30_gram1705_right := by decide +kernel

private def box27686_30_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1705_left.bind (run row27686Orientation.signs 28 0x637064a56073a6537632637060737632405184906370983081738073763287a150a16371403143a761758173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1706_run0 : Option (Grid 12) := box27686_30_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1706_run0_eq : (box27686_30_gram1705_left.bind (run row27686Orientation.signs 28 0x637064a56073a6537632637060737632405184906370983081738073763287a150a16371403143a761758173a07387a175a154a1a471a371)) = box27686_30_gram1706_run0 := by decide +kernel

private theorem box27686_30_gram1706_run : box27686_30_gram1705_left.bind (run row27686Orientation.signs 28 0x637064a56073a6537632637060737632405184906370983081738073763287a150a16371403143a761758173a07387a175a154a1a471a371) = box27686_30_gram1706_run0 :=
  box27686_30_gram1706_run0_eq

private def box27686_30_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1706_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1706_left : Option (Grid 12) := box27686_30_gram1706_leftRows.map Grid.ofRows
private theorem box27686_30_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1706_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1706_left := by decide +kernel

private def box27686_30_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1706_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1706_right : Option (Grid 12) := box27686_30_gram1706_rightRows.map Grid.ofRows
private theorem box27686_30_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1706_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1706_right := by decide +kernel

private def box27686_30_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1706_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a154a1a47154716371537143717031))).map Grid.toRows)
private def box27686_30_gram1707_run0 : Option (Grid 12) := box27686_30_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1707_run0_eq : (box27686_30_gram1706_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a154a1a47154716371537143717031)) = box27686_30_gram1707_run0 := by decide +kernel

private def box27686_30_gram1707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1707_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6867396539843))).map Grid.toRows)
private def box27686_30_gram1707_run32 : Option (Grid 12) := box27686_30_gram1707_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1707_run32_eq : (box27686_30_gram1707_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6867396539843)) = box27686_30_gram1707_run32 := by decide +kernel

private theorem box27686_30_gram1707_run : box27686_30_gram1706_left.bind (run row27686Orientation.signs 38 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a154a1a47154716371537143717031) = box27686_30_gram1707_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a154a1a47154716371537143717031 box27686_30_gram1707_run0_eq (box27686_30_gram1707_run32_eq)

def box27686_30_gram1707 : Tree 12 := .close 38 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a154a1a47154716371537143717031
private theorem box27686_30_gram1707_checked : box27686_30_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1706_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1707_run (by decide +kernel)

private def box27686_30_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1706_right.bind (run row27686Orientation.signs 32 0x98b6967186719831762186b996b898b6617586738173763287a1967198317621637096b863a861759783867381732173a653763287a16371637032709830a675617581738073607391436072763287a175a1a37143717031))).map Grid.toRows)
private def box27686_30_gram1708_run0 : Option (Grid 12) := box27686_30_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1708_run0_eq : (box27686_30_gram1706_right.bind (run row27686Orientation.signs 32 0x98b6967186719831762186b996b898b6617586738173763287a1967198317621637096b863a861759783867381732173a653763287a16371637032709830a675617581738073607391436072763287a175a1a37143717031)) = box27686_30_gram1708_run0 := by decide +kernel

private def box27686_30_gram1708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1708_run0.bind (run row27686Orientation.signs 12 0x98b6967186719831762186b996b898b66175867381737632))).map Grid.toRows)
private def box27686_30_gram1708_run32 : Option (Grid 12) := box27686_30_gram1708_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1708_run32_eq : (box27686_30_gram1708_run0.bind (run row27686Orientation.signs 12 0x98b6967186719831762186b996b898b66175867381737632)) = box27686_30_gram1708_run32 := by decide +kernel

private theorem box27686_30_gram1708_run : box27686_30_gram1706_right.bind (run row27686Orientation.signs 44 0x98b6967186719831762186b996b898b6617586738173763287a1967198317621637096b863a861759783867381732173a653763287a16371637032709830a675617581738073607391436072763287a175a1a37143717031) = box27686_30_gram1708_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967186719831762186b996b898b6617586738173763287a1967198317621637096b863a861759783867381732173a653763287a16371637032709830a675617581738073607391436072763287a175a1a37143717031 box27686_30_gram1708_run0_eq (box27686_30_gram1708_run32_eq)

def box27686_30_gram1708 : Tree 12 := .close 44 0x98b6967186719831762186b996b898b6617586738173763287a1967198317621637096b863a861759783867381732173a653763287a16371637032709830a675617581738073607391436072763287a175a1a37143717031
private theorem box27686_30_gram1708_checked : box27686_30_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1706_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1708_run (by decide +kernel)

def box27686_30_gram1706 : Tree 12 := .split 28 0x637064a56073a6537632637060737632405184906370983081738073763287a150a16371403143a761758173a07387a175a154a1a471a371 1 7 (-35352679045231) box27686_30_gram1707 box27686_30_gram1708
private theorem box27686_30_gram1706_checked : box27686_30_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1705_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1706_run box27686_30_gram1706_left_eq box27686_30_gram1706_right_eq box27686_30_gram1707_checked box27686_30_gram1708_checked

private def box27686_30_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1705_right.bind (run row27686Orientation.signs 16 0x817387a1637081736073763287a16370817360737632637076326371617575a1))).map Grid.toRows)
private def box27686_30_gram1709_run0 : Option (Grid 12) := box27686_30_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1709_run0_eq : (box27686_30_gram1705_right.bind (run row27686Orientation.signs 16 0x817387a1637081736073763287a16370817360737632637076326371617575a1)) = box27686_30_gram1709_run0 := by decide +kernel

private theorem box27686_30_gram1709_run : box27686_30_gram1705_right.bind (run row27686Orientation.signs 16 0x817387a1637081736073763287a16370817360737632637076326371617575a1) = box27686_30_gram1709_run0 :=
  box27686_30_gram1709_run0_eq

private def box27686_30_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1709_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1709_left : Option (Grid 12) := box27686_30_gram1709_leftRows.map Grid.ofRows
private theorem box27686_30_gram1709_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1709_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1709_left := by decide +kernel

private def box27686_30_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1709_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1709_right : Option (Grid 12) := box27686_30_gram1709_rightRows.map Grid.ofRows
private theorem box27686_30_gram1709_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1709_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1709_right := by decide +kernel

private def box27686_30_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1709_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a596756084867380739753a653645398439043763287a184a1547163715371437195414031849063703270983043a764a5a6756175917497839183917381738073607387a175a1a4715471a37163717031))).map Grid.toRows)
private def box27686_30_gram1710_run0 : Option (Grid 12) := box27686_30_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1710_run0_eq : (box27686_30_gram1709_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a596756084867380739753a653645398439043763287a184a1547163715371437195414031849063703270983043a764a5a6756175917497839183917381738073607387a175a1a4715471a37163717031)) = box27686_30_gram1710_run0 := by decide +kernel

private def box27686_30_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1710_run0.bind (run row27686Orientation.signs 13 0x6490648086b996b864a596756084867380739753a65364539843))).map Grid.toRows)
private def box27686_30_gram1710_run32 : Option (Grid 12) := box27686_30_gram1710_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1710_run32_eq : (box27686_30_gram1710_run0.bind (run row27686Orientation.signs 13 0x6490648086b996b864a596756084867380739753a65364539843)) = box27686_30_gram1710_run32 := by decide +kernel

private theorem box27686_30_gram1710_run : box27686_30_gram1709_left.bind (run row27686Orientation.signs 45 0x6490648086b996b864a596756084867380739753a653645398439043763287a184a1547163715371437195414031849063703270983043a764a5a6756175917497839183917381738073607387a175a1a4715471a37163717031) = box27686_30_gram1710_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6490648086b996b864a596756084867380739753a653645398439043763287a184a1547163715371437195414031849063703270983043a764a5a6756175917497839183917381738073607387a175a1a4715471a37163717031 box27686_30_gram1710_run0_eq (box27686_30_gram1710_run32_eq)

def box27686_30_gram1710 : Tree 12 := .close 45 0x6490648086b996b864a596756084867380739753a653645398439043763287a184a1547163715371437195414031849063703270983043a764a5a6756175917497839183917381738073607387a175a1a4715471a37163717031
private theorem box27686_30_gram1710_checked : box27686_30_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1709_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1710_run (by decide +kernel)

private def box27686_30_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1709_right.bind (run row27686Orientation.signs 32 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b8617597838673817321738073914390436352763287a16371537163703270983043a7617552738173a073807360736072763287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram1711_run0 : Option (Grid 12) := box27686_30_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1711_run0_eq : (box27686_30_gram1709_right.bind (run row27686Orientation.signs 32 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b8617597838673817321738073914390436352763287a16371537163703270983043a7617552738173a073807360736072763287a175a1a471a3716371537143717031)) = box27686_30_gram1711_run0 := by decide +kernel

private def box27686_30_gram1711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1711_run0.bind (run row27686Orientation.signs 17 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b86175))).map Grid.toRows)
private def box27686_30_gram1711_run32 : Option (Grid 12) := box27686_30_gram1711_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1711_run32_eq : (box27686_30_gram1711_run0.bind (run row27686Orientation.signs 17 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b86175)) = box27686_30_gram1711_run32 := by decide +kernel

private theorem box27686_30_gram1711_run : box27686_30_gram1709_right.bind (run row27686Orientation.signs 49 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b8617597838673817321738073914390436352763287a16371537163703270983043a7617552738173a073807360736072763287a175a1a471a3716371537143717031) = box27686_30_gram1711_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b8617597838673817321738073914390436352763287a16371537163703270983043a7617552738173a073807360736072763287a175a1a471a3716371537143717031 box27686_30_gram1711_run0_eq (box27686_30_gram1711_run32_eq)

def box27686_30_gram1711 : Tree 12 := .close 49 0x618086b996b860a898b6a67561758173807387a1a671967186717621983096b8617597838673817321738073914390436352763287a16371537163703270983043a7617552738173a073807360736072763287a175a1a471a3716371537143717031
private theorem box27686_30_gram1711_checked : box27686_30_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1709_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1711_run (by decide +kernel)

def box27686_30_gram1709 : Tree 12 := .split 16 0x817387a1637081736073763287a16370817360737632637076326371617575a1 1 7 (-35352679045231) box27686_30_gram1710 box27686_30_gram1711
private theorem box27686_30_gram1709_checked : box27686_30_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1705_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1709_run box27686_30_gram1709_left_eq box27686_30_gram1709_right_eq box27686_30_gram1710_checked box27686_30_gram1711_checked

def box27686_30_gram1705 : Tree 12 := .split 8 0x32705073765363726072537170313270 1 10 (69172133647245) box27686_30_gram1706 box27686_30_gram1709
private theorem box27686_30_gram1705_checked : box27686_30_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1704_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1705_run box27686_30_gram1705_left_eq box27686_30_gram1705_right_eq box27686_30_gram1706_checked box27686_30_gram1709_checked

private def box27686_30_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1704_right.bind (run row27686Orientation.signs 10 0x21733270b3a8765363726072a371537170313270))).map Grid.toRows)
private def box27686_30_gram1712_run0 : Option (Grid 12) := box27686_30_gram1712_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1712_run0_eq : (box27686_30_gram1704_right.bind (run row27686Orientation.signs 10 0x21733270b3a8765363726072a371537170313270)) = box27686_30_gram1712_run0 := by decide +kernel

private theorem box27686_30_gram1712_run : box27686_30_gram1704_right.bind (run row27686Orientation.signs 10 0x21733270b3a8765363726072a371537170313270) = box27686_30_gram1712_run0 :=
  box27686_30_gram1712_run0_eq

private def box27686_30_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1712_run0 0 0 1 10 (69172133647245) false).map Grid.toRows)
private def box27686_30_gram1712_left : Option (Grid 12) := box27686_30_gram1712_leftRows.map Grid.ofRows
private theorem box27686_30_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1712_run0 0 0 1 10 (69172133647245) false = box27686_30_gram1712_left := by decide +kernel

private def box27686_30_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1712_run0 0 0 1 10 (69172133647245) true).map Grid.toRows)
private def box27686_30_gram1712_right : Option (Grid 12) := box27686_30_gram1712_rightRows.map Grid.ofRows
private theorem box27686_30_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1712_run0 0 0 1 10 (69172133647245) true = box27686_30_gram1712_right := by decide +kernel

private def box27686_30_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1712_left.bind (run row27686Orientation.signs 28 0x92a084906370b197b175b781a081a971b1939783918381736073763287a182a163719831b1756175a983b78391838173a07387a175a1a271))).map Grid.toRows)
private def box27686_30_gram1713_run0 : Option (Grid 12) := box27686_30_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1713_run0_eq : (box27686_30_gram1712_left.bind (run row27686Orientation.signs 28 0x92a084906370b197b175b781a081a971b1939783918381736073763287a182a163719831b1756175a983b78391838173a07387a175a1a271)) = box27686_30_gram1713_run0 := by decide +kernel

private theorem box27686_30_gram1713_run : box27686_30_gram1712_left.bind (run row27686Orientation.signs 28 0x92a084906370b197b175b781a081a971b1939783918381736073763287a182a163719831b1756175a983b78391838173a07387a175a1a271) = box27686_30_gram1713_run0 :=
  box27686_30_gram1713_run0_eq

private def box27686_30_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1713_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1713_left : Option (Grid 12) := box27686_30_gram1713_leftRows.map Grid.ofRows
private theorem box27686_30_gram1713_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1713_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1713_left := by decide +kernel

private def box27686_30_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1713_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1713_right : Option (Grid 12) := box27686_30_gram1713_rightRows.map Grid.ofRows
private theorem box27686_30_gram1713_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1713_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1713_right := by decide +kernel

private def box27686_30_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1713_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a154a1a47163717031))).map Grid.toRows)
private def box27686_30_gram1714_run0 : Option (Grid 12) := box27686_30_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1714_run0_eq : (box27686_30_gram1713_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a154a1a47163717031)) = box27686_30_gram1714_run0 := by decide +kernel

private def box27686_30_gram1714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1714_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_30_gram1714_run32 : Option (Grid 12) := box27686_30_gram1714_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1714_run32_eq : (box27686_30_gram1714_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_30_gram1714_run32 := by decide +kernel

private theorem box27686_30_gram1714_run : box27686_30_gram1713_left.bind (run row27686Orientation.signs 33 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a154a1a47163717031) = box27686_30_gram1714_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a154a1a47163717031 box27686_30_gram1714_run0_eq (box27686_30_gram1714_run32_eq)

def box27686_30_gram1714 : Tree 12 := .close 33 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a154a1a47163717031
private theorem box27686_30_gram1714_checked : box27686_30_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1713_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1714_run (by decide +kernel)

private def box27686_30_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1713_right.bind (run row27686Orientation.signs 32 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b7927632b781b2816371983192a021a06370327043a7b297b197b1756175a98397838273a0736073914390436072763287a175a1b781a971a471a3714371a2717031))).map Grid.toRows)
private def box27686_30_gram1715_run0 : Option (Grid 12) := box27686_30_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1715_run0_eq : (box27686_30_gram1713_right.bind (run row27686Orientation.signs 32 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b7927632b781b2816371983192a021a06370327043a7b297b197b1756175a98397838273a0736073914390436072763287a175a1b781a971a471a3714371a2717031)) = box27686_30_gram1715_run0 := by decide +kernel

private def box27686_30_gram1715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1715_run0.bind (run row27686Orientation.signs 20 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b792))).map Grid.toRows)
private def box27686_30_gram1715_run32 : Option (Grid 12) := box27686_30_gram1715_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1715_run32_eq : (box27686_30_gram1715_run0.bind (run row27686Orientation.signs 20 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b792)) = box27686_30_gram1715_run32 := by decide +kernel

private theorem box27686_30_gram1715_run : box27686_30_gram1713_right.bind (run row27686Orientation.signs 52 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b7927632b781b2816371983192a021a06370327043a7b297b197b1756175a98397838273a0736073914390436072763287a175a1b781a971a471a3714371a2717031) = box27686_30_gram1715_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b7927632b781b2816371983192a021a06370327043a7b297b197b1756175a98397838273a0736073914390436072763287a175a1b781a971a471a3714371a2717031 box27686_30_gram1715_run0_eq (box27686_30_gram1715_run32_eq)

def box27686_30_gram1715 : Tree 12 := .close 52 0x90b898b686738073b0727632b781b281967196b863a8b197b176a675b17561758673a6539143b7927632b781b2816371983192a021a06370327043a7b297b197b1756175a98397838273a0736073914390436072763287a175a1b781a971a471a3714371a2717031
private theorem box27686_30_gram1715_checked : box27686_30_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1713_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1715_run (by decide +kernel)

def box27686_30_gram1713 : Tree 12 := .split 28 0x92a084906370b197b175b781a081a971b1939783918381736073763287a182a163719831b1756175a983b78391838173a07387a175a1a271 1 7 (-35352679045231) box27686_30_gram1714 box27686_30_gram1715
private theorem box27686_30_gram1713_checked : box27686_30_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1712_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1713_run box27686_30_gram1713_left_eq box27686_30_gram1713_right_eq box27686_30_gram1714_checked box27686_30_gram1715_checked

private def box27686_30_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1712_right.bind (run row27686Orientation.signs 27 0x63707632637060737632405184904390637098308073763287a150a1a0816371405161758173a0738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1716_run0 : Option (Grid 12) := box27686_30_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1716_run0_eq : (box27686_30_gram1712_right.bind (run row27686Orientation.signs 27 0x63707632637060737632405184904390637098308073763287a150a1a0816371405161758173a0738073507387a175a154a1a471a371)) = box27686_30_gram1716_run0 := by decide +kernel

private theorem box27686_30_gram1716_run : box27686_30_gram1712_right.bind (run row27686Orientation.signs 27 0x63707632637060737632405184904390637098308073763287a150a1a0816371405161758173a0738073507387a175a154a1a471a371) = box27686_30_gram1716_run0 :=
  box27686_30_gram1716_run0_eq

private def box27686_30_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1716_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1716_left : Option (Grid 12) := box27686_30_gram1716_leftRows.map Grid.ofRows
private theorem box27686_30_gram1716_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1716_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram1716_left := by decide +kernel

private def box27686_30_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1716_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1716_right : Option (Grid 12) := box27686_30_gram1716_rightRows.map Grid.ofRows
private theorem box27686_30_gram1716_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1716_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram1716_right := by decide +kernel

private def box27686_30_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1716_left.bind (run row27686Orientation.signs 32 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a1847154716371537143714051954150316370327096b843a764a5a67561756084918386738173a07380735073a653645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_30_gram1717_run0 : Option (Grid 12) := box27686_30_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1717_run0_eq : (box27686_30_gram1716_left.bind (run row27686Orientation.signs 32 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a1847154716371537143714051954150316370327096b843a764a5a67561756084918386738173a07380735073a653645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031)) = box27686_30_gram1717_run0 := by decide +kernel

private def box27686_30_gram1717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1717_run0.bind (run row27686Orientation.signs 25 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a184715471637153714371405195415031))).map Grid.toRows)
private def box27686_30_gram1717_run32 : Option (Grid 12) := box27686_30_gram1717_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1717_run32_eq : (box27686_30_gram1717_run0.bind (run row27686Orientation.signs 25 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a184715471637153714371405195415031)) = box27686_30_gram1717_run32 := by decide +kernel

private theorem box27686_30_gram1717_run : box27686_30_gram1716_left.bind (run row27686Orientation.signs 57 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a1847154716371537143714051954150316370327096b843a764a5a67561756084918386738173a07380735073a653645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031) = box27686_30_gram1717_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a1847154716371537143714051954150316370327096b843a764a5a67561756084918386738173a07380735073a653645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031 box27686_30_gram1717_run0_eq (box27686_30_gram1717_run32_eq)

def box27686_30_gram1717 : Tree 12 := .close 57 0xa480846086b996b898b664a59675608484939783867380739753a6539843763287a1847154716371537143714051954150316370327096b843a764a5a67561756084918386738173a07380735073a653645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031
private theorem box27686_30_gram1717_checked : box27686_30_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1716_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1717_run (by decide +kernel)

private def box27686_30_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1716_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186717621983096b8617597838673817321738073763287a16371637032706175607275a17031))).map Grid.toRows)
private def box27686_30_gram1718_run0 : Option (Grid 12) := box27686_30_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1718_run0_eq : (box27686_30_gram1716_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186717621983096b8617597838673817321738073763287a16371637032706175607275a17031)) = box27686_30_gram1718_run0 := by decide +kernel

private theorem box27686_30_gram1718_run : box27686_30_gram1716_right.bind (run row27686Orientation.signs 23 0x86b996b898b6967186717621983096b8617597838673817321738073763287a16371637032706175607275a17031) = box27686_30_gram1718_run0 :=
  box27686_30_gram1718_run0_eq

def box27686_30_gram1718 : Tree 12 := .close 23 0x86b996b898b6967186717621983096b8617597838673817321738073763287a16371637032706175607275a17031
private theorem box27686_30_gram1718_checked : box27686_30_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1716_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1718_run (by decide +kernel)

def box27686_30_gram1716 : Tree 12 := .split 27 0x63707632637060737632405184904390637098308073763287a150a1a0816371405161758173a0738073507387a175a154a1a471a371 1 7 (-35352679045231) box27686_30_gram1717 box27686_30_gram1718
private theorem box27686_30_gram1716_checked : box27686_30_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1712_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1716_run box27686_30_gram1716_left_eq box27686_30_gram1716_right_eq box27686_30_gram1717_checked box27686_30_gram1718_checked

def box27686_30_gram1712 : Tree 12 := .split 10 0x21733270b3a8765363726072a371537170313270 1 10 (69172133647245) box27686_30_gram1713 box27686_30_gram1716
private theorem box27686_30_gram1712_checked : box27686_30_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1704_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1712_run box27686_30_gram1712_left_eq box27686_30_gram1712_right_eq box27686_30_gram1713_checked box27686_30_gram1716_checked

def box27686_30_gram1704 : Tree 12 := .split 2 0x75a17031 3 7 (98063949202180) box27686_30_gram1705 box27686_30_gram1712
private theorem box27686_30_gram1704_checked : box27686_30_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1702_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1704_run box27686_30_gram1704_left_eq box27686_30_gram1704_right_eq box27686_30_gram1705_checked box27686_30_gram1712_checked

def box27686_30_gram1702 : Tree 12 := .split 5 0x97839830807387a18173 1 7 (-40828986136859) box27686_30_gram1703 box27686_30_gram1704
theorem box27686_30_gram1702_checked : box27686_30_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1690_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1702_run box27686_30_gram1702_left_eq box27686_30_gram1702_right_eq box27686_30_gram1703_checked box27686_30_gram1704_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
