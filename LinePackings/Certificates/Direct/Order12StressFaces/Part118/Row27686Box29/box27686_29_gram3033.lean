module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram3033_run : box27686_29_gram3009_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3009_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3009_right

private def box27686_29_gram3033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_right 0 0 1 7 (-51686353907356) false).map Grid.toRows)
private def box27686_29_gram3033_left : Option (Grid 12) := box27686_29_gram3033_leftRows.map Grid.ofRows
private theorem box27686_29_gram3033_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_right 0 0 1 7 (-51686353907356) false = box27686_29_gram3033_left := by decide +kernel

private def box27686_29_gram3033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_right 0 0 1 7 (-51686353907356) true).map Grid.toRows)
private def box27686_29_gram3033_right : Option (Grid 12) := box27686_29_gram3033_rightRows.map Grid.ofRows
private theorem box27686_29_gram3033_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_right 0 0 1 7 (-51686353907356) true = box27686_29_gram3033_right := by decide +kernel

private def box27686_29_gram3034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3033_left.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a7615252a1a271a45154315231a3212130321043a7a2714351a321213032105471a271a0519731903182302130321084a7917321738073507375a1a471327187317031))).map Grid.toRows)
private def box27686_29_gram3034_run0 : Option (Grid 12) := box27686_29_gram3034_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3034_run0_eq : (box27686_29_gram3033_left.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a7615252a1a271a45154315231a3212130321043a7a2714351a321213032105471a271a0519731903182302130321084a7917321738073507375a1a471327187317031)) = box27686_29_gram3034_run0 := by decide +kernel

private def box27686_29_gram3034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3034_run0.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a76152))).map Grid.toRows)
private def box27686_29_gram3034_run32 : Option (Grid 12) := box27686_29_gram3034_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3034_run32_eq : (box27686_29_gram3034_run0.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a76152)) = box27686_29_gram3034_run32 := by decide +kernel

private def box27686_29_gram3034_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3034_run32.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051))).map Grid.toRows)
private def box27686_29_gram3034_run64 : Option (Grid 12) := box27686_29_gram3034_run64Rows.map Grid.ofRows
private theorem box27686_29_gram3034_run64_eq : (box27686_29_gram3034_run32.bind (run row27686Orientation.signs 32 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051)) = box27686_29_gram3034_run64 := by decide +kernel

private def box27686_29_gram3034_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3034_run64.bind (run row27686Orientation.signs 17 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a5))).map Grid.toRows)
private def box27686_29_gram3034_run96 : Option (Grid 12) := box27686_29_gram3034_run96Rows.map Grid.ofRows
private theorem box27686_29_gram3034_run96_eq : (box27686_29_gram3034_run64.bind (run row27686Orientation.signs 17 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a5)) = box27686_29_gram3034_run96 := by decide +kernel

private theorem box27686_29_gram3034_run : box27686_29_gram3033_left.bind (run row27686Orientation.signs 113 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a7615252a1a271a45154315231a3212130321043a7a2714351a321213032105471a271a0519731903182302130321084a7917321738073507375a1a471327187317031) = box27686_29_gram3034_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a7615252a1a271a45154315231a3212130321043a7a2714351a321213032105471a271a0519731903182302130321084a7917321738073507375a1a471327187317031 box27686_29_gram3034_run0_eq (run_from_eq row27686Orientation.signs 32 49 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a76152 box27686_29_gram3034_run32_eq (run_from_eq row27686Orientation.signs 32 17 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051 box27686_29_gram3034_run64_eq (box27686_29_gram3034_run96_eq)))

private def box27686_29_gram3034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3034_run96 0 0 3 7 (127102235748101) false).map Grid.toRows)
private def box27686_29_gram3034_left : Option (Grid 12) := box27686_29_gram3034_leftRows.map Grid.ofRows
private theorem box27686_29_gram3034_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3034_run96 0 0 3 7 (127102235748101) false = box27686_29_gram3034_left := by decide +kernel

private def box27686_29_gram3034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3034_run96 0 0 3 7 (127102235748101) true).map Grid.toRows)
private def box27686_29_gram3034_right : Option (Grid 12) := box27686_29_gram3034_rightRows.map Grid.ofRows
private theorem box27686_29_gram3034_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3034_run96 0 0 3 7 (127102235748101) true = box27686_29_gram3034_right := by decide +kernel

private def box27686_29_gram3035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3034_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a6218621762184a08490984043a761a58493807387a282a1a4514051534154315031a62184a082a0984043a761a58493a0738043a45140515341543170315031a62184a09840))).map Grid.toRows)
private def box27686_29_gram3035_run0 : Option (Grid 12) := box27686_29_gram3035_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3035_run0_eq : (box27686_29_gram3034_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a6218621762184a08490984043a761a58493807387a282a1a4514051534154315031a62184a082a0984043a761a58493a0738043a45140515341543170315031a62184a09840)) = box27686_29_gram3035_run0 := by decide +kernel

private def box27686_29_gram3035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3035_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a62186217621))).map Grid.toRows)
private def box27686_29_gram3035_run32 : Option (Grid 12) := box27686_29_gram3035_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3035_run32_eq : (box27686_29_gram3035_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a62186217621)) = box27686_29_gram3035_run32 := by decide +kernel

private theorem box27686_29_gram3035_run : box27686_29_gram3034_left.bind (run row27686Orientation.signs 53 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a6218621762184a08490984043a761a58493807387a282a1a4514051534154315031a62184a082a0984043a761a58493a0738043a45140515341543170315031a62184a09840) = box27686_29_gram3035_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a6218621762184a08490984043a761a58493807387a282a1a4514051534154315031a62184a082a0984043a761a58493a0738043a45140515341543170315031a62184a09840 box27686_29_gram3035_run0_eq (box27686_29_gram3035_run32_eq)

def box27686_29_gram3035 : Tree 12 := .close 53 0x862186b996b898b661a596718261a62186217621984086b996b861a59671405154315031a6218621762184a08490984043a761a58493807387a282a1a4514051534154315031a62184a082a0984043a761a58493a0738043a45140515341543170315031a62184a09840
private theorem box27686_29_gram3035_checked : box27686_29_gram3035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3034_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3035_run (by decide +kernel)

private def box27686_29_gram3036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3034_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_29_gram3036_run0 : Option (Grid 12) := box27686_29_gram3036_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3036_run0_eq : (box27686_29_gram3034_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_29_gram3036_run0 := by decide +kernel

private theorem box27686_29_gram3036_run : box27686_29_gram3034_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_29_gram3036_run0 :=
  box27686_29_gram3036_run0_eq

def box27686_29_gram3036 : Tree 12 := .close 2 0x71a57531
private theorem box27686_29_gram3036_checked : box27686_29_gram3036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3034_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3036_run (by decide +kernel)

def box27686_29_gram3034 : Tree 12 := .split 113 0xa0738043a32184a0321043a761a58043a4514051534154315031a62184a043a761a58043a4514051534154315031a621a32184a0804384a043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a0738043a4514051534154315031a62184a02130321043a761a5a271a4514051534154315031a621a3212130321043a761a5a073a271a45153415431a621a3212130321043a7615252a1a271a45154315231a3212130321043a7a2714351a321213032105471a271a0519731903182302130321084a7917321738073507375a1a471327187317031 3 7 (127102235748101) box27686_29_gram3035 box27686_29_gram3036
private theorem box27686_29_gram3034_checked : box27686_29_gram3034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3033_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3034_run box27686_29_gram3034_left_eq box27686_29_gram3034_right_eq box27686_29_gram3035_checked box27686_29_gram3036_checked

private def box27686_29_gram3037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3033_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram3037_run0 : Option (Grid 12) := box27686_29_gram3037_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3037_run0_eq : (box27686_29_gram3033_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram3037_run0 := by decide +kernel

private theorem box27686_29_gram3037_run : box27686_29_gram3033_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram3037_run0 :=
  box27686_29_gram3037_run0_eq

private def box27686_29_gram3037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3037_run0 0 0 3 7 (127102235748101) false).map Grid.toRows)
private def box27686_29_gram3037_left : Option (Grid 12) := box27686_29_gram3037_leftRows.map Grid.ofRows
private theorem box27686_29_gram3037_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3037_run0 0 0 3 7 (127102235748101) false = box27686_29_gram3037_left := by decide +kernel

private def box27686_29_gram3037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3037_run0 0 0 3 7 (127102235748101) true).map Grid.toRows)
private def box27686_29_gram3037_right : Option (Grid 12) := box27686_29_gram3037_rightRows.map Grid.ofRows
private theorem box27686_29_gram3037_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3037_run0 0 0 3 7 (127102235748101) true = box27686_29_gram3037_right := by decide +kernel

private def box27686_29_gram3038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3037_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_29_gram3038_run0 : Option (Grid 12) := box27686_29_gram3038_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3038_run0_eq : (box27686_29_gram3037_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_29_gram3038_run0 := by decide +kernel

private theorem box27686_29_gram3038_run : box27686_29_gram3037_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_29_gram3038_run0 :=
  box27686_29_gram3038_run0_eq

private def box27686_29_gram3038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3038_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram3038_left : Option (Grid 12) := box27686_29_gram3038_leftRows.map Grid.ofRows
private theorem box27686_29_gram3038_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3038_run0 0 0 1 10 (108078129635756) false = box27686_29_gram3038_left := by decide +kernel

private def box27686_29_gram3038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3038_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram3038_right : Option (Grid 12) := box27686_29_gram3038_rightRows.map Grid.ofRows
private theorem box27686_29_gram3038_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3038_run0 0 0 1 10 (108078129635756) true = box27686_29_gram3038_right := by decide +kernel

private def box27686_29_gram3039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3038_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_29_gram3039_run0 : Option (Grid 12) := box27686_29_gram3039_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3039_run0_eq : (box27686_29_gram3038_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_29_gram3039_run0 := by decide +kernel

private theorem box27686_29_gram3039_run : box27686_29_gram3038_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_29_gram3039_run0 :=
  box27686_29_gram3039_run0_eq

private def box27686_29_gram3039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3039_run0 0 0 1 7 (-40506739285598) false).map Grid.toRows)
private def box27686_29_gram3039_left : Option (Grid 12) := box27686_29_gram3039_leftRows.map Grid.ofRows
private theorem box27686_29_gram3039_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3039_run0 0 0 1 7 (-40506739285598) false = box27686_29_gram3039_left := by decide +kernel

private def box27686_29_gram3039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3039_run0 0 0 1 7 (-40506739285598) true).map Grid.toRows)
private def box27686_29_gram3039_right : Option (Grid 12) := box27686_29_gram3039_rightRows.map Grid.ofRows
private theorem box27686_29_gram3039_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3039_run0 0 0 1 7 (-40506739285598) true = box27686_29_gram3039_right := by decide +kernel

private def box27686_29_gram3040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3039_left.bind (run row27686Orientation.signs 32 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a2615287a152a1a27152712130321081738571405195419731503184902130321080739143904387a15471537184315431213043a787a3a07375a1a471a37132717031))).map Grid.toRows)
private def box27686_29_gram3040_run0 : Option (Grid 12) := box27686_29_gram3040_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3040_run0_eq : (box27686_29_gram3039_left.bind (run row27686Orientation.signs 32 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a2615287a152a1a27152712130321081738571405195419731503184902130321080739143904387a15471537184315431213043a787a3a07375a1a471a37132717031)) = box27686_29_gram3040_run0 := by decide +kernel

private def box27686_29_gram3040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3040_run0.bind (run row27686Orientation.signs 32 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a26152))).map Grid.toRows)
private def box27686_29_gram3040_run32 : Option (Grid 12) := box27686_29_gram3040_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3040_run32_eq : (box27686_29_gram3040_run0.bind (run row27686Orientation.signs 32 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a26152)) = box27686_29_gram3040_run32 := by decide +kernel

private def box27686_29_gram3040_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3040_run32.bind (run row27686Orientation.signs 6 0x409898b696758671762184a0))).map Grid.toRows)
private def box27686_29_gram3040_run64 : Option (Grid 12) := box27686_29_gram3040_run64Rows.map Grid.ofRows
private theorem box27686_29_gram3040_run64_eq : (box27686_29_gram3040_run32.bind (run row27686Orientation.signs 6 0x409898b696758671762184a0)) = box27686_29_gram3040_run64 := by decide +kernel

private theorem box27686_29_gram3040_run : box27686_29_gram3039_left.bind (run row27686Orientation.signs 70 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a2615287a152a1a27152712130321081738571405195419731503184902130321080739143904387a15471537184315431213043a787a3a07375a1a471a37132717031) = box27686_29_gram3040_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a2615287a152a1a27152712130321081738571405195419731503184902130321080739143904387a15471537184315431213043a787a3a07375a1a471a37132717031 box27686_29_gram3040_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a26152 box27686_29_gram3040_run32_eq (box27686_29_gram3040_run64_eq))

def box27686_29_gram3040 : Tree 12 := .close 70 0x409898b696758671762184a098402130321086b996b8967586756175807387a185a1854186217621849098402130321061a58273a621849098402130321061a58173a62184a0807376a2615287a152a1a27152712130321081738571405195419731503184902130321080739143904387a15471537184315431213043a787a3a07375a1a471a37132717031
private theorem box27686_29_gram3040_checked : box27686_29_gram3040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3039_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3040_run (by decide +kernel)

private def box27686_29_gram3041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3039_right.bind (run row27686Orientation.signs 8 0xa9413270914387a175a1a47143717031))).map Grid.toRows)
private def box27686_29_gram3041_run0 : Option (Grid 12) := box27686_29_gram3041_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3041_run0_eq : (box27686_29_gram3039_right.bind (run row27686Orientation.signs 8 0xa9413270914387a175a1a47143717031)) = box27686_29_gram3041_run0 := by decide +kernel

private theorem box27686_29_gram3041_run : box27686_29_gram3039_right.bind (run row27686Orientation.signs 8 0xa9413270914387a175a1a47143717031) = box27686_29_gram3041_run0 :=
  box27686_29_gram3041_run0_eq

private def box27686_29_gram3041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3041_run0 0 0 3 7 (121228865319929) false).map Grid.toRows)
private def box27686_29_gram3041_left : Option (Grid 12) := box27686_29_gram3041_leftRows.map Grid.ofRows
private theorem box27686_29_gram3041_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3041_run0 0 0 3 7 (121228865319929) false = box27686_29_gram3041_left := by decide +kernel

private def box27686_29_gram3041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3041_run0 0 0 3 7 (121228865319929) true).map Grid.toRows)
private def box27686_29_gram3041_right : Option (Grid 12) := box27686_29_gram3041_rightRows.map Grid.ofRows
private theorem box27686_29_gram3041_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3041_run0 0 0 3 7 (121228865319929) true = box27686_29_gram3041_right := by decide +kernel

private def box27686_29_gram3042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3041_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696756175867195719741973176219830617591439043762182a07692615252a1a271527197419731923192a0439021309043a2713270213043a732a7a0738073a072a3717031))).map Grid.toRows)
private def box27686_29_gram3042_run0 : Option (Grid 12) := box27686_29_gram3042_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3042_run0_eq : (box27686_29_gram3041_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696756175867195719741973176219830617591439043762182a07692615252a1a271527197419731923192a0439021309043a2713270213043a732a7a0738073a072a3717031)) = box27686_29_gram3042_run0 := by decide +kernel

private def box27686_29_gram3042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3042_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671))).map Grid.toRows)
private def box27686_29_gram3042_run32 : Option (Grid 12) := box27686_29_gram3042_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3042_run32_eq : (box27686_29_gram3042_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671)) = box27686_29_gram3042_run32 := by decide +kernel

private theorem box27686_29_gram3042_run : box27686_29_gram3041_left.bind (run row27686Orientation.signs 41 0x81628132826186b996b898b696756175867195719741973176219830617591439043762182a07692615252a1a271527197419731923192a0439021309043a2713270213043a732a7a0738073a072a3717031) = box27686_29_gram3042_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b898b696756175867195719741973176219830617591439043762182a07692615252a1a271527197419731923192a0439021309043a2713270213043a732a7a0738073a072a3717031 box27686_29_gram3042_run0_eq (box27686_29_gram3042_run32_eq)

def box27686_29_gram3042 : Tree 12 := .close 41 0x81628132826186b996b898b696756175867195719741973176219830617591439043762182a07692615252a1a271527197419731923192a0439021309043a2713270213043a732a7a0738073a072a3717031
private theorem box27686_29_gram3042_checked : box27686_29_gram3042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3041_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3042_run (by decide +kernel)

private def box27686_29_gram3043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3041_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b8967586756175957197419731862176219830213082738073914390436372615287a185a152a15271765143903270213043a732a74093857381739043a371537143717031))).map Grid.toRows)
private def box27686_29_gram3043_run0 : Option (Grid 12) := box27686_29_gram3043_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3043_run0_eq : (box27686_29_gram3041_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b8967586756175957197419731862176219830213082738073914390436372615287a185a152a15271765143903270213043a732a74093857381739043a371537143717031)) = box27686_29_gram3043_run0 := by decide +kernel

private def box27686_29_gram3043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3043_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6967563758671762186b996b896758675))).map Grid.toRows)
private def box27686_29_gram3043_run32 : Option (Grid 12) := box27686_29_gram3043_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3043_run32_eq : (box27686_29_gram3043_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b6967563758671762186b996b896758675)) = box27686_29_gram3043_run32 := by decide +kernel

private theorem box27686_29_gram3043_run : box27686_29_gram3041_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b6967563758671762186b996b8967586756175957197419731862176219830213082738073914390436372615287a185a152a15271765143903270213043a732a74093857381739043a371537143717031) = box27686_29_gram3043_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b6967563758671762186b996b8967586756175957197419731862176219830213082738073914390436372615287a185a152a15271765143903270213043a732a74093857381739043a371537143717031 box27686_29_gram3043_run0_eq (box27686_29_gram3043_run32_eq)

def box27686_29_gram3043 : Tree 12 := .close 44 0x63b996b8b39898b6967563758671762186b996b8967586756175957197419731862176219830213082738073914390436372615287a185a152a15271765143903270213043a732a74093857381739043a371537143717031
private theorem box27686_29_gram3043_checked : box27686_29_gram3043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3041_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3043_run (by decide +kernel)

def box27686_29_gram3041 : Tree 12 := .split 8 0xa9413270914387a175a1a47143717031 3 7 (121228865319929) box27686_29_gram3042 box27686_29_gram3043
private theorem box27686_29_gram3041_checked : box27686_29_gram3041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3039_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3041_run box27686_29_gram3041_left_eq box27686_29_gram3041_right_eq box27686_29_gram3042_checked box27686_29_gram3043_checked

def box27686_29_gram3039 : Tree 12 := .split 1 0xa051 1 7 (-40506739285598) box27686_29_gram3040 box27686_29_gram3041
private theorem box27686_29_gram3039_checked : box27686_29_gram3039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3038_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3039_run box27686_29_gram3039_left_eq box27686_29_gram3039_right_eq box27686_29_gram3040_checked box27686_29_gram3041_checked

private theorem box27686_29_gram3044_run : box27686_29_gram3038_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3038_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3038_right

private def box27686_29_gram3044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3038_right 0 0 1 7 (-40506739285598) false).map Grid.toRows)
private def box27686_29_gram3044_left : Option (Grid 12) := box27686_29_gram3044_leftRows.map Grid.ofRows
private theorem box27686_29_gram3044_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3038_right 0 0 1 7 (-40506739285598) false = box27686_29_gram3044_left := by decide +kernel

private def box27686_29_gram3044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3038_right 0 0 1 7 (-40506739285598) true).map Grid.toRows)
private def box27686_29_gram3044_right : Option (Grid 12) := box27686_29_gram3044_rightRows.map Grid.ofRows
private theorem box27686_29_gram3044_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3038_right 0 0 1 7 (-40506739285598) true = box27686_29_gram3044_right := by decide +kernel

private def box27686_29_gram3045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3044_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271a62121303210615252a19571a27152714351a0514051954197315031213032108073914390435471537184315431213084a743a787a375a1a471a37132717031))).map Grid.toRows)
private def box27686_29_gram3045_run0 : Option (Grid 12) := box27686_29_gram3045_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3045_run0_eq : (box27686_29_gram3044_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271a62121303210615252a19571a27152714351a0514051954197315031213032108073914390435471537184315431213084a743a787a375a1a471a37132717031)) = box27686_29_gram3045_run0 := by decide +kernel

private def box27686_29_gram3045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3045_run0.bind (run row27686Orientation.signs 31 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271))).map Grid.toRows)
private def box27686_29_gram3045_run32 : Option (Grid 12) := box27686_29_gram3045_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3045_run32_eq : (box27686_29_gram3045_run0.bind (run row27686Orientation.signs 31 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271)) = box27686_29_gram3045_run32 := by decide +kernel

private theorem box27686_29_gram3045_run : box27686_29_gram3044_left.bind (run row27686Orientation.signs 63 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271a62121303210615252a19571a27152714351a0514051954197315031213032108073914390435471537184315431213084a743a787a375a1a471a37132717031) = box27686_29_gram3045_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271a62121303210615252a19571a27152714351a0514051954197315031213032108073914390435471537184315431213084a743a787a375a1a471a37132717031 box27686_29_gram3045_run0_eq (box27686_29_gram3045_run32_eq)

def box27686_29_gram3045 : Tree 12 := .close 63 0x108381a280a2826186b996b898b661a5a67196718621762182a0984086b996756175762184a06175762198402130321061a5804376a2a62184a061a5a271a62121303210615252a19571a27152714351a0514051954197315031213032108073914390435471537184315431213084a743a787a375a1a471a37132717031
private theorem box27686_29_gram3045_checked : box27686_29_gram3045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3044_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3045_run (by decide +kernel)

private def box27686_29_gram3046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3044_right.bind (run row27686Orientation.signs 32 0x96b898b698a3a983a372a9719871967186717621a3212130321032a721a7617587a3a372a2717621a3212130321021a79143615252a1a27152712130321021a7a271213032a7a97475a1a371437176519731))).map Grid.toRows)
private def box27686_29_gram3046_run0 : Option (Grid 12) := box27686_29_gram3046_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3046_run0_eq : (box27686_29_gram3044_right.bind (run row27686Orientation.signs 32 0x96b898b698a3a983a372a9719871967186717621a3212130321032a721a7617587a3a372a2717621a3212130321021a79143615252a1a27152712130321021a7a271213032a7a97475a1a371437176519731)) = box27686_29_gram3046_run0 := by decide +kernel

private def box27686_29_gram3046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3046_run0.bind (run row27686Orientation.signs 9 0x96b898b698a3a983a372a971987196718671))).map Grid.toRows)
private def box27686_29_gram3046_run32 : Option (Grid 12) := box27686_29_gram3046_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3046_run32_eq : (box27686_29_gram3046_run0.bind (run row27686Orientation.signs 9 0x96b898b698a3a983a372a971987196718671)) = box27686_29_gram3046_run32 := by decide +kernel

private theorem box27686_29_gram3046_run : box27686_29_gram3044_right.bind (run row27686Orientation.signs 41 0x96b898b698a3a983a372a9719871967186717621a3212130321032a721a7617587a3a372a2717621a3212130321021a79143615252a1a27152712130321021a7a271213032a7a97475a1a371437176519731) = box27686_29_gram3046_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b698a3a983a372a9719871967186717621a3212130321032a721a7617587a3a372a2717621a3212130321021a79143615252a1a27152712130321021a7a271213032a7a97475a1a371437176519731 box27686_29_gram3046_run0_eq (box27686_29_gram3046_run32_eq)

def box27686_29_gram3046 : Tree 12 := .close 41 0x96b898b698a3a983a372a9719871967186717621a3212130321032a721a7617587a3a372a2717621a3212130321021a79143615252a1a27152712130321021a7a271213032a7a97475a1a371437176519731
private theorem box27686_29_gram3046_checked : box27686_29_gram3046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3044_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3046_run (by decide +kernel)

def box27686_29_gram3044 : Tree 12 := .split 0 0x0 1 7 (-40506739285598) box27686_29_gram3045 box27686_29_gram3046
private theorem box27686_29_gram3044_checked : box27686_29_gram3044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3038_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3044_run box27686_29_gram3044_left_eq box27686_29_gram3044_right_eq box27686_29_gram3045_checked box27686_29_gram3046_checked

def box27686_29_gram3038 : Tree 12 := .split 2 0x50737031 1 10 (108078129635756) box27686_29_gram3039 box27686_29_gram3044
private theorem box27686_29_gram3038_checked : box27686_29_gram3038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3037_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3038_run box27686_29_gram3038_left_eq box27686_29_gram3038_right_eq box27686_29_gram3039_checked box27686_29_gram3044_checked

private def box27686_29_gram3047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3037_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213082738073507332717031))).map Grid.toRows)
private def box27686_29_gram3047_run0 : Option (Grid 12) := box27686_29_gram3047_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3047_run0_eq : (box27686_29_gram3037_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213082738073507332717031)) = box27686_29_gram3047_run0 := by decide +kernel

private theorem box27686_29_gram3047_run : box27686_29_gram3037_right.bind (run row27686Orientation.signs 12 0x213032102130321021303210213082738073507332717031) = box27686_29_gram3047_run0 :=
  box27686_29_gram3047_run0_eq

private def box27686_29_gram3047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3047_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram3047_left : Option (Grid 12) := box27686_29_gram3047_leftRows.map Grid.ofRows
private theorem box27686_29_gram3047_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3047_run0 0 0 1 10 (108078129635756) false = box27686_29_gram3047_left := by decide +kernel

private def box27686_29_gram3047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3047_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram3047_right : Option (Grid 12) := box27686_29_gram3047_rightRows.map Grid.ofRows
private theorem box27686_29_gram3047_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3047_run0 0 0 1 10 (108078129635756) true = box27686_29_gram3047_right := by decide +kernel

private def box27686_29_gram3048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3047_left.bind (run row27686Orientation.signs 17 0x43908173904387a14031439063204031602143a787a2a37275a182a1a471a271a051))).map Grid.toRows)
private def box27686_29_gram3048_run0 : Option (Grid 12) := box27686_29_gram3048_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3048_run0_eq : (box27686_29_gram3047_left.bind (run row27686Orientation.signs 17 0x43908173904387a14031439063204031602143a787a2a37275a182a1a471a271a051)) = box27686_29_gram3048_run0 := by decide +kernel

private theorem box27686_29_gram3048_run : box27686_29_gram3047_left.bind (run row27686Orientation.signs 17 0x43908173904387a14031439063204031602143a787a2a37275a182a1a471a271a051) = box27686_29_gram3048_run0 :=
  box27686_29_gram3048_run0_eq

private def box27686_29_gram3048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3048_run0 0 0 1 7 (-40506739285598) false).map Grid.toRows)
private def box27686_29_gram3048_left : Option (Grid 12) := box27686_29_gram3048_leftRows.map Grid.ofRows
private theorem box27686_29_gram3048_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3048_run0 0 0 1 7 (-40506739285598) false = box27686_29_gram3048_left := by decide +kernel

private def box27686_29_gram3048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3048_run0 0 0 1 7 (-40506739285598) true).map Grid.toRows)
private def box27686_29_gram3048_right : Option (Grid 12) := box27686_29_gram3048_rightRows.map Grid.ofRows
private theorem box27686_29_gram3048_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3048_run0 0 0 1 7 (-40506739285598) true = box27686_29_gram3048_right := by decide +kernel

private def box27686_29_gram3049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3048_left.bind (run row27686Orientation.signs 32 0x856252a1a2718261862182a02130321086b996b896756175859386738173a0738073635287a195715371a2715271a351974195419731543176219830213043a7a37581738073765391439043615287a175a1a47163715371437152713271873175317031))).map Grid.toRows)
private def box27686_29_gram3049_run0 : Option (Grid 12) := box27686_29_gram3049_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3049_run0_eq : (box27686_29_gram3048_left.bind (run row27686Orientation.signs 32 0x856252a1a2718261862182a02130321086b996b896756175859386738173a0738073635287a195715371a2715271a351974195419731543176219830213043a7a37581738073765391439043615287a175a1a47163715371437152713271873175317031)) = box27686_29_gram3049_run0 := by decide +kernel

private def box27686_29_gram3049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3049_run0.bind (run row27686Orientation.signs 18 0x856252a1a2718261862182a02130321086b996b896756175859386738173a07380736352))).map Grid.toRows)
private def box27686_29_gram3049_run32 : Option (Grid 12) := box27686_29_gram3049_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3049_run32_eq : (box27686_29_gram3049_run0.bind (run row27686Orientation.signs 18 0x856252a1a2718261862182a02130321086b996b896756175859386738173a07380736352)) = box27686_29_gram3049_run32 := by decide +kernel

private theorem box27686_29_gram3049_run : box27686_29_gram3048_left.bind (run row27686Orientation.signs 50 0x856252a1a2718261862182a02130321086b996b896756175859386738173a0738073635287a195715371a2715271a351974195419731543176219830213043a7a37581738073765391439043615287a175a1a47163715371437152713271873175317031) = box27686_29_gram3049_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x856252a1a2718261862182a02130321086b996b896756175859386738173a0738073635287a195715371a2715271a351974195419731543176219830213043a7a37581738073765391439043615287a175a1a47163715371437152713271873175317031 box27686_29_gram3049_run0_eq (box27686_29_gram3049_run32_eq)

def box27686_29_gram3049 : Tree 12 := .close 50 0x856252a1a2718261862182a02130321086b996b896756175859386738173a0738073635287a195715371a2715271a351974195419731543176219830213043a7a37581738073765391439043615287a175a1a47163715371437152713271873175317031
private theorem box27686_29_gram3049_checked : box27686_29_gram3049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3048_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3049_run (by decide +kernel)

private def box27686_29_gram3050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3048_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617585937093957182719741762198a021308620321061a5914387a1a9715371a9419731a621602143908230213032a740938173a07380739143904376a2615275a152a1a471a3714371a27187317031))).map Grid.toRows)
private def box27686_29_gram3050_run0 : Option (Grid 12) := box27686_29_gram3050_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3050_run0_eq : (box27686_29_gram3048_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617585937093957182719741762198a021308620321061a5914387a1a9715371a9419731a621602143908230213032a740938173a07380739143904376a2615275a152a1a471a3714371a27187317031)) = box27686_29_gram3050_run0 := by decide +kernel

private def box27686_29_gram3050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3050_run0.bind (run row27686Orientation.signs 17 0x6082607276816081826186b996b896758675617585937093957182719741762198a0))).map Grid.toRows)
private def box27686_29_gram3050_run32 : Option (Grid 12) := box27686_29_gram3050_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3050_run32_eq : (box27686_29_gram3050_run0.bind (run row27686Orientation.signs 17 0x6082607276816081826186b996b896758675617585937093957182719741762198a0)) = box27686_29_gram3050_run32 := by decide +kernel

private theorem box27686_29_gram3050_run : box27686_29_gram3048_right.bind (run row27686Orientation.signs 49 0x6082607276816081826186b996b896758675617585937093957182719741762198a021308620321061a5914387a1a9715371a9419731a621602143908230213032a740938173a07380739143904376a2615275a152a1a471a3714371a27187317031) = box27686_29_gram3050_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6082607276816081826186b996b896758675617585937093957182719741762198a021308620321061a5914387a1a9715371a9419731a621602143908230213032a740938173a07380739143904376a2615275a152a1a471a3714371a27187317031 box27686_29_gram3050_run0_eq (box27686_29_gram3050_run32_eq)

def box27686_29_gram3050 : Tree 12 := .close 49 0x6082607276816081826186b996b896758675617585937093957182719741762198a021308620321061a5914387a1a9715371a9419731a621602143908230213032a740938173a07380739143904376a2615275a152a1a471a3714371a27187317031
private theorem box27686_29_gram3050_checked : box27686_29_gram3050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3048_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3050_run (by decide +kernel)

def box27686_29_gram3048 : Tree 12 := .split 17 0x43908173904387a14031439063204031602143a787a2a37275a182a1a471a271a051 1 7 (-40506739285598) box27686_29_gram3049 box27686_29_gram3050
private theorem box27686_29_gram3048_checked : box27686_29_gram3048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3047_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3048_run box27686_29_gram3048_left_eq box27686_29_gram3048_right_eq box27686_29_gram3049_checked box27686_29_gram3050_checked

private def box27686_29_gram3051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3047_right.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a76175762143902130321061a5904376a2a372a27140515431a62121303210615252a150a1a27182a08230213043a732a7a073a37275a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram3051_run0 : Option (Grid 12) := box27686_29_gram3051_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3051_run0_eq : (box27686_29_gram3047_right.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a76175762143902130321061a5904376a2a372a27140515431a62121303210615252a150a1a27182a08230213043a732a7a073a37275a154a1a471a371a271a051)) = box27686_29_gram3051_run0 := by decide +kernel

private def box27686_29_gram3051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3051_run0.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a7))).map Grid.toRows)
private def box27686_29_gram3051_run32 : Option (Grid 12) := box27686_29_gram3051_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3051_run32_eq : (box27686_29_gram3051_run0.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a7)) = box27686_29_gram3051_run32 := by decide +kernel

private def box27686_29_gram3051_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3051_run32.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621))).map Grid.toRows)
private def box27686_29_gram3051_run64 : Option (Grid 12) := box27686_29_gram3051_run64Rows.map Grid.ofRows
private theorem box27686_29_gram3051_run64_eq : (box27686_29_gram3051_run32.bind (run row27686Orientation.signs 32 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621)) = box27686_29_gram3051_run64 := by decide +kernel

private def box27686_29_gram3051_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3051_run64.bind (run row27686Orientation.signs 26 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1))).map Grid.toRows)
private def box27686_29_gram3051_run96 : Option (Grid 12) := box27686_29_gram3051_run96Rows.map Grid.ofRows
private theorem box27686_29_gram3051_run96_eq : (box27686_29_gram3051_run64.bind (run row27686Orientation.signs 26 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1)) = box27686_29_gram3051_run96 := by decide +kernel

private theorem box27686_29_gram3051_run : box27686_29_gram3047_right.bind (run row27686Orientation.signs 122 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a76175762143902130321061a5904376a2a372a27140515431a62121303210615252a150a1a27182a08230213043a732a7a073a37275a154a1a471a371a271a051) = box27686_29_gram3051_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a76175762143902130321061a5904376a2a372a27140515431a62121303210615252a150a1a27182a08230213043a732a7a073a37275a154a1a471a371a271a051 box27686_29_gram3051_run0_eq (run_from_eq row27686Orientation.signs 32 58 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a7 box27686_29_gram3051_run32_eq (run_from_eq row27686Orientation.signs 32 26 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621 box27686_29_gram3051_run64_eq (box27686_29_gram3051_run96_eq)))

def box27686_29_gram3051 : Tree 12 := .close 122 0x8162813282a1826186b996b898b661a5819381a2a6719671826197318621762198a086b996b898b661a580739143904387a282a1a971a6719671a2718261a94197318621762198a043902130321086b996b843a798b661a5a07380739143904387a2a37282a1a971a6719671a271a94197318621762198a043902130321043a761a5a07380739143904387a2a37282a1a971a671a2714051a94197315431762143902130321043a761a591439043a372a62143a76175762143902130321061a5904376a2a372a27140515431a62121303210615252a150a1a27182a08230213043a732a7a073a37275a154a1a471a371a271a051
private theorem box27686_29_gram3051_checked : box27686_29_gram3051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3047_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3051_run (by decide +kernel)

def box27686_29_gram3047 : Tree 12 := .split 12 0x213032102130321021303210213082738073507332717031 1 10 (108078129635756) box27686_29_gram3048 box27686_29_gram3051
private theorem box27686_29_gram3047_checked : box27686_29_gram3047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3037_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3047_run box27686_29_gram3047_left_eq box27686_29_gram3047_right_eq box27686_29_gram3048_checked box27686_29_gram3051_checked

def box27686_29_gram3037 : Tree 12 := .split 1 0x75a1 3 7 (127102235748101) box27686_29_gram3038 box27686_29_gram3047
private theorem box27686_29_gram3037_checked : box27686_29_gram3037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3033_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3037_run box27686_29_gram3037_left_eq box27686_29_gram3037_right_eq box27686_29_gram3038_checked box27686_29_gram3047_checked

def box27686_29_gram3033 : Tree 12 := .split 0 0x0 1 7 (-51686353907356) box27686_29_gram3034 box27686_29_gram3037
theorem box27686_29_gram3033_checked : box27686_29_gram3033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3009_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3033_run box27686_29_gram3033_left_eq box27686_29_gram3033_right_eq box27686_29_gram3034_checked box27686_29_gram3037_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
