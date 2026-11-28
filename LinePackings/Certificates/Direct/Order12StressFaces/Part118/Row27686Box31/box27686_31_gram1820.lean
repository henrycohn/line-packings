module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram1820_run : box27686_31_gram1808_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1808_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1808_right

private def box27686_31_gram1820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1808_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1820_left : Option (Grid 12) := box27686_31_gram1820_leftRows.map Grid.ofRows
private theorem box27686_31_gram1820_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1808_right 0 0 1 7 (-41300402572187) false = box27686_31_gram1820_left := by decide +kernel

private def box27686_31_gram1820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1808_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1820_right : Option (Grid 12) := box27686_31_gram1820_rightRows.map Grid.ofRows
private theorem box27686_31_gram1820_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1808_right 0 0 1 7 (-41300402572187) true = box27686_31_gram1820_right := by decide +kernel

private def box27686_31_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1820_left.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840b3988193b78381734081a271984064a5917497832173807387a184a1403184a0849032709830b3a884a743a7a983a2738173a073807387a154a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram1821_run0 : Option (Grid 12) := box27686_31_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1821_run0_eq : (box27686_31_gram1820_left.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840b3988193b78381734081a271984064a5917497832173807387a184a1403184a0849032709830b3a884a743a7a983a2738173a073807387a154a1a471a3717031)) = box27686_31_gram1821_run0 := by decide +kernel

private def box27686_31_gram1821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1821_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840))).map Grid.toRows)
private def box27686_31_gram1821_run32 : Option (Grid 12) := box27686_31_gram1821_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1821_run32_eq : (box27686_31_gram1821_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840)) = box27686_31_gram1821_run32 := by decide +kernel

private def box27686_31_gram1821_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1821_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a0))).map Grid.toRows)
private def box27686_31_gram1821_run64 : Option (Grid 12) := box27686_31_gram1821_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1821_run64_eq : (box27686_31_gram1821_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a0)) = box27686_31_gram1821_run64 := by decide +kernel

private def box27686_31_gram1821_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1821_run64.bind (run row27686Orientation.signs 9 0x90b8b072b781b180b098b197819397839183))).map Grid.toRows)
private def box27686_31_gram1821_run96 : Option (Grid 12) := box27686_31_gram1821_run96Rows.map Grid.ofRows
private theorem box27686_31_gram1821_run96_eq : (box27686_31_gram1821_run64.bind (run row27686Orientation.signs 9 0x90b8b072b781b180b098b197819397839183)) = box27686_31_gram1821_run96 := by decide +kernel

private theorem box27686_31_gram1821_run : box27686_31_gram1820_left.bind (run row27686Orientation.signs 105 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840b3988193b78381734081a271984064a5917497832173807387a184a1403184a0849032709830b3a884a743a7a983a2738173a073807387a154a1a471a3717031) = box27686_31_gram1821_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840b3988193b78381734081a271984064a5917497832173807387a184a1403184a0849032709830b3a884a743a7a983a2738173a073807387a154a1a471a3717031 box27686_31_gram1821_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840 box27686_31_gram1821_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a0 box27686_31_gram1821_run64_eq (box27686_31_gram1821_run96_eq)))

def box27686_31_gram1821 : Tree 12 := .close 105 0x90b8b072b781b180b098b19781939783918381738073b06287a1b781b2819741873190319840b198b297b1976084917481939783918382738173217380736472607287a1b7817081408184718731903192a042a0849032709840b198b197917481939783b1839183817387a182a1b781a081708140818471a94197419031b3989174b1939783b18391838173807387a19840b3988193b78381734081a271984064a5917497832173807387a184a1403184a0849032709830b3a884a743a7a983a2738173a073807387a154a1a471a3717031
private theorem box27686_31_gram1821_checked : box27686_31_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1820_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1821_run (by decide +kernel)

private def box27686_31_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1820_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_31_gram1822_run0 : Option (Grid 12) := box27686_31_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1822_run0_eq : (box27686_31_gram1820_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_31_gram1822_run0 := by decide +kernel

private theorem box27686_31_gram1822_run : box27686_31_gram1820_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_31_gram1822_run0 :=
  box27686_31_gram1822_run0_eq

private def box27686_31_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1822_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram1822_left : Option (Grid 12) := box27686_31_gram1822_leftRows.map Grid.ofRows
private theorem box27686_31_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1822_run0 0 0 3 7 (98393156724221) false = box27686_31_gram1822_left := by decide +kernel

private def box27686_31_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1822_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram1822_right : Option (Grid 12) := box27686_31_gram1822_rightRows.map Grid.ofRows
private theorem box27686_31_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1822_run0 0 0 3 7 (98393156724221) true = box27686_31_gram1822_right := by decide +kernel

private def box27686_31_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1822_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270))).map Grid.toRows)
private def box27686_31_gram1823_run0 : Option (Grid 12) := box27686_31_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1823_run0_eq : (box27686_31_gram1822_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270)) = box27686_31_gram1823_run0 := by decide +kernel

private theorem box27686_31_gram1823_run : box27686_31_gram1822_left.bind (run row27686Orientation.signs 6 0x327076536372607270313270) = box27686_31_gram1823_run0 :=
  box27686_31_gram1823_run0_eq

private def box27686_31_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1823_run0 0 0 1 10 (69642018960806) false).map Grid.toRows)
private def box27686_31_gram1823_left : Option (Grid 12) := box27686_31_gram1823_leftRows.map Grid.ofRows
private theorem box27686_31_gram1823_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1823_run0 0 0 1 10 (69642018960806) false = box27686_31_gram1823_left := by decide +kernel

private def box27686_31_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1823_run0 0 0 1 10 (69642018960806) true).map Grid.toRows)
private def box27686_31_gram1823_right : Option (Grid 12) := box27686_31_gram1823_rightRows.map Grid.ofRows
private theorem box27686_31_gram1823_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1823_run0 0 0 1 10 (69642018960806) true = box27686_31_gram1823_right := by decide +kernel

private def box27686_31_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1823_left.bind (run row27686Orientation.signs 22 0x64a5849063709830817380736073a653763287a163708173763284a16371403143a7a675617575a1a471a371))).map Grid.toRows)
private def box27686_31_gram1824_run0 : Option (Grid 12) := box27686_31_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1824_run0_eq : (box27686_31_gram1823_left.bind (run row27686Orientation.signs 22 0x64a5849063709830817380736073a653763287a163708173763284a16371403143a7a675617575a1a471a371)) = box27686_31_gram1824_run0 := by decide +kernel

private theorem box27686_31_gram1824_run : box27686_31_gram1823_left.bind (run row27686Orientation.signs 22 0x64a5849063709830817380736073a653763287a163708173763284a16371403143a7a675617575a1a471a371) = box27686_31_gram1824_run0 :=
  box27686_31_gram1824_run0_eq

private def box27686_31_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1824_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1824_left : Option (Grid 12) := box27686_31_gram1824_leftRows.map Grid.ofRows
private theorem box27686_31_gram1824_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1824_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1824_left := by decide +kernel

private def box27686_31_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1824_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1824_right : Option (Grid 12) := box27686_31_gram1824_rightRows.map Grid.ofRows
private theorem box27686_31_gram1824_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1824_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1824_right := by decide +kernel

private def box27686_31_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1824_left.bind (run row27686Orientation.signs 32 0x846086b996b864a56084849386738073a65396539843763287a184715471637153714371954140316370327043a764a5a6756175608491749783918381738073a65364536072763287a175a184a154a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1825_run0 : Option (Grid 12) := box27686_31_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1825_run0_eq : (box27686_31_gram1824_left.bind (run row27686Orientation.signs 32 0x846086b996b864a56084849386738073a65396539843763287a184715471637153714371954140316370327043a764a5a6756175608491749783918381738073a65364536072763287a175a184a154a1a4715471a3716371537143717031)) = box27686_31_gram1825_run0 := by decide +kernel

private def box27686_31_gram1825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1825_run0.bind (run row27686Orientation.signs 15 0x846086b996b864a56084849386738073a65396539843763287a184715471))).map Grid.toRows)
private def box27686_31_gram1825_run32 : Option (Grid 12) := box27686_31_gram1825_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1825_run32_eq : (box27686_31_gram1825_run0.bind (run row27686Orientation.signs 15 0x846086b996b864a56084849386738073a65396539843763287a184715471)) = box27686_31_gram1825_run32 := by decide +kernel

private theorem box27686_31_gram1825_run : box27686_31_gram1824_left.bind (run row27686Orientation.signs 47 0x846086b996b864a56084849386738073a65396539843763287a184715471637153714371954140316370327043a764a5a6756175608491749783918381738073a65364536072763287a175a184a154a1a4715471a3716371537143717031) = box27686_31_gram1825_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x846086b996b864a56084849386738073a65396539843763287a184715471637153714371954140316370327043a764a5a6756175608491749783918381738073a65364536072763287a175a184a154a1a4715471a3716371537143717031 box27686_31_gram1825_run0_eq (box27686_31_gram1825_run32_eq)

def box27686_31_gram1825 : Tree 12 := .close 47 0x846086b996b864a56084849386738073a65396539843763287a184715471637153714371954140316370327043a764a5a6756175608491749783918381738073a65364536072763287a175a184a154a1a4715471a3716371537143717031
private theorem box27686_31_gram1825_checked : box27686_31_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1824_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1825_run (by decide +kernel)

private def box27686_31_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1824_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719831762196b86175978386738173763287a1637063a8867381732173a6539143763263716370327043a7a67561756072763287a175a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram1826_run0 : Option (Grid 12) := box27686_31_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1826_run0_eq : (box27686_31_gram1824_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719831762196b86175978386738173763287a1637063a8867381732173a6539143763263716370327043a7a67561756072763287a175a1a471a3717031)) = box27686_31_gram1826_run0 := by decide +kernel

private def box27686_31_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1826_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_31_gram1826_run32 : Option (Grid 12) := box27686_31_gram1826_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1826_run32_eq : (box27686_31_gram1826_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_31_gram1826_run32 := by decide +kernel

private theorem box27686_31_gram1826_run : box27686_31_gram1824_right.bind (run row27686Orientation.signs 35 0x86b996b898b6967186719831762196b86175978386738173763287a1637063a8867381732173a6539143763263716370327043a7a67561756072763287a175a1a471a3717031) = box27686_31_gram1826_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967186719831762196b86175978386738173763287a1637063a8867381732173a6539143763263716370327043a7a67561756072763287a175a1a471a3717031 box27686_31_gram1826_run0_eq (box27686_31_gram1826_run32_eq)

def box27686_31_gram1826 : Tree 12 := .close 35 0x86b996b898b6967186719831762196b86175978386738173763287a1637063a8867381732173a6539143763263716370327043a7a67561756072763287a175a1a471a3717031
private theorem box27686_31_gram1826_checked : box27686_31_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1824_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1826_run (by decide +kernel)

def box27686_31_gram1824 : Tree 12 := .split 22 0x64a5849063709830817380736073a653763287a163708173763284a16371403143a7a675617575a1a471a371 1 7 (-35863253350089) box27686_31_gram1825 box27686_31_gram1826
private theorem box27686_31_gram1824_checked : box27686_31_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1823_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1824_run box27686_31_gram1824_left_eq box27686_31_gram1824_right_eq box27686_31_gram1825_checked box27686_31_gram1826_checked

private def box27686_31_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1823_right.bind (run row27686Orientation.signs 10 0x637081736073763287a1637076326371617575a1))).map Grid.toRows)
private def box27686_31_gram1827_run0 : Option (Grid 12) := box27686_31_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1827_run0_eq : (box27686_31_gram1823_right.bind (run row27686Orientation.signs 10 0x637081736073763287a1637076326371617575a1)) = box27686_31_gram1827_run0 := by decide +kernel

private theorem box27686_31_gram1827_run : box27686_31_gram1823_right.bind (run row27686Orientation.signs 10 0x637081736073763287a1637076326371617575a1) = box27686_31_gram1827_run0 :=
  box27686_31_gram1827_run0_eq

private def box27686_31_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1827_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1827_left : Option (Grid 12) := box27686_31_gram1827_leftRows.map Grid.ofRows
private theorem box27686_31_gram1827_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1827_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1827_left := by decide +kernel

private def box27686_31_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1827_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1827_right : Option (Grid 12) := box27686_31_gram1827_rightRows.map Grid.ofRows
private theorem box27686_31_gram1827_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1827_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1827_right := by decide +kernel

private def box27686_31_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1827_left.bind (run row27686Orientation.signs 32 0x70626081768086b996b89675617560848493978386738073975364539843763287a184a163715371437140519541849063703270983043a764a5a6756175917497839183917381738073607350736072763287a175a154a1a4715471a37163717031))).map Grid.toRows)
private def box27686_31_gram1828_run0 : Option (Grid 12) := box27686_31_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1828_run0_eq : (box27686_31_gram1827_left.bind (run row27686Orientation.signs 32 0x70626081768086b996b89675617560848493978386738073975364539843763287a184a163715371437140519541849063703270983043a764a5a6756175917497839183917381738073607350736072763287a175a154a1a4715471a37163717031)) = box27686_31_gram1828_run0 := by decide +kernel

private def box27686_31_gram1828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1828_run0.bind (run row27686Orientation.signs 17 0x70626081768086b996b89675617560848493978386738073975364539843763287a1))).map Grid.toRows)
private def box27686_31_gram1828_run32 : Option (Grid 12) := box27686_31_gram1828_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1828_run32_eq : (box27686_31_gram1828_run0.bind (run row27686Orientation.signs 17 0x70626081768086b996b89675617560848493978386738073975364539843763287a1)) = box27686_31_gram1828_run32 := by decide +kernel

private theorem box27686_31_gram1828_run : box27686_31_gram1827_left.bind (run row27686Orientation.signs 49 0x70626081768086b996b89675617560848493978386738073975364539843763287a184a163715371437140519541849063703270983043a764a5a6756175917497839183917381738073607350736072763287a175a154a1a4715471a37163717031) = box27686_31_gram1828_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x70626081768086b996b89675617560848493978386738073975364539843763287a184a163715371437140519541849063703270983043a764a5a6756175917497839183917381738073607350736072763287a175a154a1a4715471a37163717031 box27686_31_gram1828_run0_eq (box27686_31_gram1828_run32_eq)

def box27686_31_gram1828 : Tree 12 := .close 49 0x70626081768086b996b89675617560848493978386738073975364539843763287a184a163715371437140519541849063703270983043a764a5a6756175917497839183917381738073607350736072763287a175a154a1a4715471a37163717031
private theorem box27686_31_gram1828_checked : box27686_31_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1827_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1828_run (by decide +kernel)

private def box27686_31_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1827_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967186717621983096b861759783867381732173807391439043763287a1637163703270983043a761758173807360736072763287a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram1829_run0 : Option (Grid 12) := box27686_31_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1829_run0_eq : (box27686_31_gram1827_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967186717621983096b861759783867381732173807391439043763287a1637163703270983043a761758173807360736072763287a175a1a471a371637143717031)) = box27686_31_gram1829_run0 := by decide +kernel

private def box27686_31_gram1829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1829_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b661758273817387a19671))).map Grid.toRows)
private def box27686_31_gram1829_run32 : Option (Grid 12) := box27686_31_gram1829_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1829_run32_eq : (box27686_31_gram1829_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b661758273817387a19671)) = box27686_31_gram1829_run32 := by decide +kernel

private theorem box27686_31_gram1829_run : box27686_31_gram1827_right.bind (run row27686Orientation.signs 41 0x826186b996b898b661758273817387a1967186717621983096b861759783867381732173807391439043763287a1637163703270983043a761758173807360736072763287a175a1a471a371637143717031) = box27686_31_gram1829_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b661758273817387a1967186717621983096b861759783867381732173807391439043763287a1637163703270983043a761758173807360736072763287a175a1a471a371637143717031 box27686_31_gram1829_run0_eq (box27686_31_gram1829_run32_eq)

def box27686_31_gram1829 : Tree 12 := .close 41 0x826186b996b898b661758273817387a1967186717621983096b861759783867381732173807391439043763287a1637163703270983043a761758173807360736072763287a175a1a471a371637143717031
private theorem box27686_31_gram1829_checked : box27686_31_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1827_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1829_run (by decide +kernel)

def box27686_31_gram1827 : Tree 12 := .split 10 0x637081736073763287a1637076326371617575a1 1 7 (-35863253350089) box27686_31_gram1828 box27686_31_gram1829
private theorem box27686_31_gram1827_checked : box27686_31_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1823_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1827_run box27686_31_gram1827_left_eq box27686_31_gram1827_right_eq box27686_31_gram1828_checked box27686_31_gram1829_checked

def box27686_31_gram1823 : Tree 12 := .split 6 0x327076536372607270313270 1 10 (69642018960806) box27686_31_gram1824 box27686_31_gram1827
private theorem box27686_31_gram1823_checked : box27686_31_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1822_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1823_run box27686_31_gram1823_left_eq box27686_31_gram1823_right_eq box27686_31_gram1824_checked box27686_31_gram1827_checked

private def box27686_31_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1822_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270))).map Grid.toRows)
private def box27686_31_gram1830_run0 : Option (Grid 12) := box27686_31_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1830_run0_eq : (box27686_31_gram1822_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270)) = box27686_31_gram1830_run0 := by decide +kernel

private theorem box27686_31_gram1830_run : box27686_31_gram1822_right.bind (run row27686Orientation.signs 8 0x21733270765363726072537170313270) = box27686_31_gram1830_run0 :=
  box27686_31_gram1830_run0_eq

private def box27686_31_gram1830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1830_run0 0 0 1 10 (69642018960806) false).map Grid.toRows)
private def box27686_31_gram1830_left : Option (Grid 12) := box27686_31_gram1830_leftRows.map Grid.ofRows
private theorem box27686_31_gram1830_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1830_run0 0 0 1 10 (69642018960806) false = box27686_31_gram1830_left := by decide +kernel

private def box27686_31_gram1830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1830_run0 0 0 1 10 (69642018960806) true).map Grid.toRows)
private def box27686_31_gram1830_right : Option (Grid 12) := box27686_31_gram1830_rightRows.map Grid.ofRows
private theorem box27686_31_gram1830_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1830_run0 0 0 1 10 (69642018960806) true = box27686_31_gram1830_right := by decide +kernel

private def box27686_31_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1830_left.bind (run row27686Orientation.signs 32 0x84906370b197b175978360737632b781983192a06370b193b78391838173763287a182a1a9716371b3a8b0a8b1756175a983b78397838173a073807387a175a1a371a271))).map Grid.toRows)
private def box27686_31_gram1831_run0 : Option (Grid 12) := box27686_31_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1831_run0_eq : (box27686_31_gram1830_left.bind (run row27686Orientation.signs 32 0x84906370b197b175978360737632b781983192a06370b193b78391838173763287a182a1a9716371b3a8b0a8b1756175a983b78397838173a073807387a175a1a371a271)) = box27686_31_gram1831_run0 := by decide +kernel

private def box27686_31_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1831_run0.bind (run row27686Orientation.signs 2 0x84906370))).map Grid.toRows)
private def box27686_31_gram1831_run32 : Option (Grid 12) := box27686_31_gram1831_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1831_run32_eq : (box27686_31_gram1831_run0.bind (run row27686Orientation.signs 2 0x84906370)) = box27686_31_gram1831_run32 := by decide +kernel

private theorem box27686_31_gram1831_run : box27686_31_gram1830_left.bind (run row27686Orientation.signs 34 0x84906370b197b175978360737632b781983192a06370b193b78391838173763287a182a1a9716371b3a8b0a8b1756175a983b78397838173a073807387a175a1a371a271) = box27686_31_gram1831_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x84906370b197b175978360737632b781983192a06370b193b78391838173763287a182a1a9716371b3a8b0a8b1756175a983b78397838173a073807387a175a1a371a271 box27686_31_gram1831_run0_eq (box27686_31_gram1831_run32_eq)

private def box27686_31_gram1831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1831_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1831_left : Option (Grid 12) := box27686_31_gram1831_leftRows.map Grid.ofRows
private theorem box27686_31_gram1831_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1831_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram1831_left := by decide +kernel

private def box27686_31_gram1831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1831_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1831_right : Option (Grid 12) := box27686_31_gram1831_rightRows.map Grid.ofRows
private theorem box27686_31_gram1831_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1831_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram1831_right := by decide +kernel

private def box27686_31_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1831_left.bind (run row27686Orientation.signs 32 0x864086b996b898b664a58493867380736073a65396539843763287a184715471637153714371405195416370327096b843a7a675617591749783918386738173607350736072763287a175a184a154a1a47163717031))).map Grid.toRows)
private def box27686_31_gram1832_run0 : Option (Grid 12) := box27686_31_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1832_run0_eq : (box27686_31_gram1831_left.bind (run row27686Orientation.signs 32 0x864086b996b898b664a58493867380736073a65396539843763287a184715471637153714371405195416370327096b843a7a675617591749783918386738173607350736072763287a175a184a154a1a47163717031)) = box27686_31_gram1832_run0 := by decide +kernel

private def box27686_31_gram1832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1832_run0.bind (run row27686Orientation.signs 11 0x864086b996b898b664a58493867380736073a6539653))).map Grid.toRows)
private def box27686_31_gram1832_run32 : Option (Grid 12) := box27686_31_gram1832_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1832_run32_eq : (box27686_31_gram1832_run0.bind (run row27686Orientation.signs 11 0x864086b996b898b664a58493867380736073a6539653)) = box27686_31_gram1832_run32 := by decide +kernel

private theorem box27686_31_gram1832_run : box27686_31_gram1831_left.bind (run row27686Orientation.signs 43 0x864086b996b898b664a58493867380736073a65396539843763287a184715471637153714371405195416370327096b843a7a675617591749783918386738173607350736072763287a175a184a154a1a47163717031) = box27686_31_gram1832_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x864086b996b898b664a58493867380736073a65396539843763287a184715471637153714371405195416370327096b843a7a675617591749783918386738173607350736072763287a175a184a154a1a47163717031 box27686_31_gram1832_run0_eq (box27686_31_gram1832_run32_eq)

def box27686_31_gram1832 : Tree 12 := .close 43 0x864086b996b898b664a58493867380736073a65396539843763287a184715471637153714371405195416370327096b843a7a675617591749783918386738173607350736072763287a175a184a154a1a47163717031
private theorem box27686_31_gram1832_checked : box27686_31_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1831_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1832_run (by decide +kernel)

private def box27686_31_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1831_right.bind (run row27686Orientation.signs 32 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673b792b0627632b781b281637192a021a063703270b297b197b1756175a98397838273a07380736073914390436072763287a175a1b781a971a3714371a2717031))).map Grid.toRows)
private def box27686_31_gram1833_run0 : Option (Grid 12) := box27686_31_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1833_run0_eq : (box27686_31_gram1831_right.bind (run row27686Orientation.signs 32 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673b792b0627632b781b281637192a021a063703270b297b197b1756175a98397838273a07380736073914390436072763287a175a1b781a971a3714371a2717031)) = box27686_31_gram1833_run0 := by decide +kernel

private def box27686_31_gram1833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1833_run0.bind (run row27686Orientation.signs 18 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673))).map Grid.toRows)
private def box27686_31_gram1833_run32 : Option (Grid 12) := box27686_31_gram1833_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1833_run32_eq : (box27686_31_gram1833_run0.bind (run row27686Orientation.signs 18 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673)) = box27686_31_gram1833_run32 := by decide +kernel

private theorem box27686_31_gram1833_run : box27686_31_gram1831_right.bind (run row27686Orientation.signs 50 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673b792b0627632b781b281637192a021a063703270b297b197b1756175a98397838273a07380736073914390436072763287a175a1b781a971a3714371a2717031) = box27686_31_gram1833_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673b792b0627632b781b281637192a021a063703270b297b197b1756175a98397838273a07380736073914390436072763287a175a1b781a971a3714371a2717031 box27686_31_gram1833_run0_eq (box27686_31_gram1833_run32_eq)

def box27686_31_gram1833 : Tree 12 := .close 50 0x90b898b68673b072b781b281967198317621b180637096b8b098b197b176b17561758673b792b0627632b781b281637192a021a063703270b297b197b1756175a98397838273a07380736073914390436072763287a175a1b781a971a3714371a2717031
private theorem box27686_31_gram1833_checked : box27686_31_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1831_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1833_run (by decide +kernel)

def box27686_31_gram1831 : Tree 12 := .split 34 0x84906370b197b175978360737632b781983192a06370b193b78391838173763287a182a1a9716371b3a8b0a8b1756175a983b78397838173a073807387a175a1a371a271 1 7 (-35863253350089) box27686_31_gram1832 box27686_31_gram1833
private theorem box27686_31_gram1831_checked : box27686_31_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1830_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1831_run box27686_31_gram1831_left_eq box27686_31_gram1831_right_eq box27686_31_gram1832_checked box27686_31_gram1833_checked

private def box27686_31_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1830_right.bind (run row27686Orientation.signs 12 0x8490637098308173807376326370763287a16371617575a1))).map Grid.toRows)
private def box27686_31_gram1834_run0 : Option (Grid 12) := box27686_31_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1834_run0_eq : (box27686_31_gram1830_right.bind (run row27686Orientation.signs 12 0x8490637098308173807376326370763287a16371617575a1)) = box27686_31_gram1834_run0 := by decide +kernel

private theorem box27686_31_gram1834_run : box27686_31_gram1830_right.bind (run row27686Orientation.signs 12 0x8490637098308173807376326370763287a16371617575a1) = box27686_31_gram1834_run0 :=
  box27686_31_gram1834_run0_eq

private def box27686_31_gram1834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1834_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1834_left : Option (Grid 12) := box27686_31_gram1834_leftRows.map Grid.ofRows
private theorem box27686_31_gram1834_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1834_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1834_left := by decide +kernel

private def box27686_31_gram1834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1834_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1834_right : Option (Grid 12) := box27686_31_gram1834_rightRows.map Grid.ofRows
private theorem box27686_31_gram1834_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1834_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1834_right := by decide +kernel

private def box27686_31_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1834_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a59675608484939783867380739753a653645398439043763287a184715471637153714371405195416370327043a764a5a675617581736073507391436072763287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1835_run0 : Option (Grid 12) := box27686_31_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1835_run0_eq : (box27686_31_gram1834_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a59675608484939783867380739753a653645398439043763287a184715471637153714371405195416370327043a764a5a675617581736073507391436072763287a175a184a1a4715471a3716371537143717031)) = box27686_31_gram1835_run0 := by decide +kernel

private def box27686_31_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1835_run0.bind (run row27686Orientation.signs 15 0x6490648086b996b864a59675608484939783867380739753a65364539843))).map Grid.toRows)
private def box27686_31_gram1835_run32 : Option (Grid 12) := box27686_31_gram1835_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1835_run32_eq : (box27686_31_gram1835_run0.bind (run row27686Orientation.signs 15 0x6490648086b996b864a59675608484939783867380739753a65364539843)) = box27686_31_gram1835_run32 := by decide +kernel

private theorem box27686_31_gram1835_run : box27686_31_gram1834_left.bind (run row27686Orientation.signs 47 0x6490648086b996b864a59675608484939783867380739753a653645398439043763287a184715471637153714371405195416370327043a764a5a675617581736073507391436072763287a175a184a1a4715471a3716371537143717031) = box27686_31_gram1835_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6490648086b996b864a59675608484939783867380739753a653645398439043763287a184715471637153714371405195416370327043a764a5a675617581736073507391436072763287a175a184a1a4715471a3716371537143717031 box27686_31_gram1835_run0_eq (box27686_31_gram1835_run32_eq)

def box27686_31_gram1835 : Tree 12 := .close 47 0x6490648086b996b864a59675608484939783867380739753a653645398439043763287a184715471637153714371405195416370327043a764a5a675617581736073507391436072763287a175a184a1a4715471a3716371537143717031
private theorem box27686_31_gram1835_checked : box27686_31_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1834_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1835_run (by decide +kernel)

private def box27686_31_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1834_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a16371637032709830617581738073607390436072763287a175a1637143717031))).map Grid.toRows)
private def box27686_31_gram1836_run0 : Option (Grid 12) := box27686_31_gram1836_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1836_run0_eq : (box27686_31_gram1834_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a16371637032709830617581738073607390436072763287a175a1637143717031)) = box27686_31_gram1836_run0 := by decide +kernel

private def box27686_31_gram1836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1836_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_31_gram1836_run32 : Option (Grid 12) := box27686_31_gram1836_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1836_run32_eq : (box27686_31_gram1836_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_31_gram1836_run32 := by decide +kernel

private theorem box27686_31_gram1836_run : box27686_31_gram1834_right.bind (run row27686Orientation.signs 33 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a16371637032709830617581738073607390436072763287a175a1637143717031) = box27686_31_gram1836_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a16371637032709830617581738073607390436072763287a175a1637143717031 box27686_31_gram1836_run0_eq (box27686_31_gram1836_run32_eq)

def box27686_31_gram1836 : Tree 12 := .close 33 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a16371637032709830617581738073607390436072763287a175a1637143717031
private theorem box27686_31_gram1836_checked : box27686_31_gram1836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1834_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1836_run (by decide +kernel)

def box27686_31_gram1834 : Tree 12 := .split 12 0x8490637098308173807376326370763287a16371617575a1 1 7 (-35863253350089) box27686_31_gram1835 box27686_31_gram1836
private theorem box27686_31_gram1834_checked : box27686_31_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1830_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1834_run box27686_31_gram1834_left_eq box27686_31_gram1834_right_eq box27686_31_gram1835_checked box27686_31_gram1836_checked

def box27686_31_gram1830 : Tree 12 := .split 8 0x21733270765363726072537170313270 1 10 (69642018960806) box27686_31_gram1831 box27686_31_gram1834
private theorem box27686_31_gram1830_checked : box27686_31_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1822_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1830_run box27686_31_gram1830_left_eq box27686_31_gram1830_right_eq box27686_31_gram1831_checked box27686_31_gram1834_checked

def box27686_31_gram1822 : Tree 12 := .split 2 0x75a17031 3 7 (98393156724221) box27686_31_gram1823 box27686_31_gram1830
private theorem box27686_31_gram1822_checked : box27686_31_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1820_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1822_run box27686_31_gram1822_left_eq box27686_31_gram1822_right_eq box27686_31_gram1823_checked box27686_31_gram1830_checked

def box27686_31_gram1820 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram1821 box27686_31_gram1822
theorem box27686_31_gram1820_checked : box27686_31_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1808_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1820_run box27686_31_gram1820_left_eq box27686_31_gram1820_right_eq box27686_31_gram1821_checked box27686_31_gram1822_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
