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
private def box27686_30_gram3177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3157_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram3177_run0 : Option (Grid 12) := box27686_30_gram3177_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3177_run0_eq : (box27686_30_gram3157_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram3177_run0 := by decide +kernel

private theorem box27686_30_gram3177_run : box27686_30_gram3157_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram3177_run0 :=
  box27686_30_gram3177_run0_eq

private def box27686_30_gram3177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3177_run0 0 0 1 7 (-51391522361056) false).map Grid.toRows)
private def box27686_30_gram3177_left : Option (Grid 12) := box27686_30_gram3177_leftRows.map Grid.ofRows
private theorem box27686_30_gram3177_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3177_run0 0 0 1 7 (-51391522361056) false = box27686_30_gram3177_left := by decide +kernel

private def box27686_30_gram3177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3177_run0 0 0 1 7 (-51391522361056) true).map Grid.toRows)
private def box27686_30_gram3177_right : Option (Grid 12) := box27686_30_gram3177_rightRows.map Grid.ofRows
private theorem box27686_30_gram3177_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3177_run0 0 0 1 7 (-51391522361056) true = box27686_30_gram3177_right := by decide +kernel

private def box27686_30_gram3178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3177_left.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1a271a451534154315231a3212130321043a7a2714351a321213032105471a271a05182302130321084a721738073504375a1a471547143713271873175317031))).map Grid.toRows)
private def box27686_30_gram3178_run0 : Option (Grid 12) := box27686_30_gram3178_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3178_run0_eq : (box27686_30_gram3177_left.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1a271a451534154315231a3212130321043a7a2714351a321213032105471a271a05182302130321084a721738073504375a1a471547143713271873175317031)) = box27686_30_gram3178_run0 := by decide +kernel

private def box27686_30_gram3178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3178_run0.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1))).map Grid.toRows)
private def box27686_30_gram3178_run32 : Option (Grid 12) := box27686_30_gram3178_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3178_run32_eq : (box27686_30_gram3178_run0.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1)) = box27686_30_gram3178_run32 := by decide +kernel

private def box27686_30_gram3178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3178_run32.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130))).map Grid.toRows)
private def box27686_30_gram3178_run64 : Option (Grid 12) := box27686_30_gram3178_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3178_run64_eq : (box27686_30_gram3178_run32.bind (run row27686Orientation.signs 32 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130)) = box27686_30_gram3178_run64 := by decide +kernel

private def box27686_30_gram3178_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3178_run64.bind (run row27686Orientation.signs 26 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5))).map Grid.toRows)
private def box27686_30_gram3178_run96 : Option (Grid 12) := box27686_30_gram3178_run96Rows.map Grid.ofRows
private theorem box27686_30_gram3178_run96_eq : (box27686_30_gram3178_run64.bind (run row27686Orientation.signs 26 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5)) = box27686_30_gram3178_run96 := by decide +kernel

private theorem box27686_30_gram3178_run : box27686_30_gram3177_left.bind (run row27686Orientation.signs 122 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1a271a451534154315231a3212130321043a7a2714351a321213032105471a271a05182302130321084a721738073504375a1a471547143713271873175317031) = box27686_30_gram3178_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1a271a451534154315231a3212130321043a7a2714351a321213032105471a271a05182302130321084a721738073504375a1a471547143713271873175317031 box27686_30_gram3178_run0_eq (run_from_eq row27686Orientation.signs 32 58 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1 box27686_30_gram3178_run32_eq (run_from_eq row27686Orientation.signs 32 26 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130 box27686_30_gram3178_run64_eq (box27686_30_gram3178_run96_eq)))

private def box27686_30_gram3178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3178_run96 0 0 3 7 (127392946700546) false).map Grid.toRows)
private def box27686_30_gram3178_left : Option (Grid 12) := box27686_30_gram3178_leftRows.map Grid.ofRows
private theorem box27686_30_gram3178_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3178_run96 0 0 3 7 (127392946700546) false = box27686_30_gram3178_left := by decide +kernel

private def box27686_30_gram3178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3178_run96 0 0 3 7 (127392946700546) true).map Grid.toRows)
private def box27686_30_gram3178_right : Option (Grid 12) := box27686_30_gram3178_rightRows.map Grid.ofRows
private theorem box27686_30_gram3178_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3178_run96 0 0 3 7 (127392946700546) true = box27686_30_gram3178_right := by decide +kernel

private def box27686_30_gram3179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3178_left.bind (run row27686Orientation.signs 32 0x73a5a3828261534186b996b843a798b661a59671a4515431a62186217621984086b996b843a761a580739671a45140519731543170315031a6218621762184a084909840))).map Grid.toRows)
private def box27686_30_gram3179_run0 : Option (Grid 12) := box27686_30_gram3179_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3179_run0_eq : (box27686_30_gram3178_left.bind (run row27686Orientation.signs 32 0x73a5a3828261534186b996b843a798b661a59671a4515431a62186217621984086b996b843a761a580739671a45140519731543170315031a6218621762184a084909840)) = box27686_30_gram3179_run0 := by decide +kernel

private def box27686_30_gram3179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3179_run0.bind (run row27686Orientation.signs 2 0x73a5a382))).map Grid.toRows)
private def box27686_30_gram3179_run32 : Option (Grid 12) := box27686_30_gram3179_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3179_run32_eq : (box27686_30_gram3179_run0.bind (run row27686Orientation.signs 2 0x73a5a382)) = box27686_30_gram3179_run32 := by decide +kernel

private theorem box27686_30_gram3179_run : box27686_30_gram3178_left.bind (run row27686Orientation.signs 34 0x73a5a3828261534186b996b843a798b661a59671a4515431a62186217621984086b996b843a761a580739671a45140519731543170315031a6218621762184a084909840) = box27686_30_gram3179_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x73a5a3828261534186b996b843a798b661a59671a4515431a62186217621984086b996b843a761a580739671a45140519731543170315031a6218621762184a084909840 box27686_30_gram3179_run0_eq (box27686_30_gram3179_run32_eq)

def box27686_30_gram3179 : Tree 12 := .close 34 0x73a5a3828261534186b996b843a798b661a59671a4515431a62186217621984086b996b843a761a580739671a45140519731543170315031a6218621762184a084909840
private theorem box27686_30_gram3179_checked : box27686_30_gram3179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3178_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3179_run (by decide +kernel)

private def box27686_30_gram3180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3178_right.bind (run row27686Orientation.signs 4 0xa175713232717531))).map Grid.toRows)
private def box27686_30_gram3180_run0 : Option (Grid 12) := box27686_30_gram3180_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3180_run0_eq : (box27686_30_gram3178_right.bind (run row27686Orientation.signs 4 0xa175713232717531)) = box27686_30_gram3180_run0 := by decide +kernel

private theorem box27686_30_gram3180_run : box27686_30_gram3178_right.bind (run row27686Orientation.signs 4 0xa175713232717531) = box27686_30_gram3180_run0 :=
  box27686_30_gram3180_run0_eq

def box27686_30_gram3180 : Tree 12 := .close 4 0xa175713232717531
private theorem box27686_30_gram3180_checked : box27686_30_gram3180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3178_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3180_run (by decide +kernel)

def box27686_30_gram3178 : Tree 12 := .split 122 0x61a591439043804387a282a1a62184a082a0804384a0321043a761a5a0738043a271a4515431a621a32184a02130321043a761a5a0738043a45140515341843154315031a621a32184a043a761a58043a271a451405153415431a62184a043a761a58043a451405154315031a621a32184a02130321043a761a5a0738043a271a4514051534154315031a621a32184a02130321043a761a5a073a271a4514051534154315031a621a3212130321043a7615252a1a271a451534154315231a3212130321043a7a2714351a321213032105471a271a05182302130321084a721738073504375a1a471547143713271873175317031 3 7 (127392946700546) box27686_30_gram3179 box27686_30_gram3180
private theorem box27686_30_gram3178_checked : box27686_30_gram3178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3177_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3178_run box27686_30_gram3178_left_eq box27686_30_gram3178_right_eq box27686_30_gram3179_checked box27686_30_gram3180_checked

private theorem box27686_30_gram3181_run : box27686_30_gram3177_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3177_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3177_right

private def box27686_30_gram3181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3177_right 0 0 3 7 (127392946700546) false).map Grid.toRows)
private def box27686_30_gram3181_left : Option (Grid 12) := box27686_30_gram3181_leftRows.map Grid.ofRows
private theorem box27686_30_gram3181_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3177_right 0 0 3 7 (127392946700546) false = box27686_30_gram3181_left := by decide +kernel

private def box27686_30_gram3181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3177_right 0 0 3 7 (127392946700546) true).map Grid.toRows)
private def box27686_30_gram3181_right : Option (Grid 12) := box27686_30_gram3181_rightRows.map Grid.ofRows
private theorem box27686_30_gram3181_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3177_right 0 0 3 7 (127392946700546) true = box27686_30_gram3181_right := by decide +kernel

private def box27686_30_gram3182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3181_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_30_gram3182_run0 : Option (Grid 12) := box27686_30_gram3182_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3182_run0_eq : (box27686_30_gram3181_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_30_gram3182_run0 := by decide +kernel

private theorem box27686_30_gram3182_run : box27686_30_gram3181_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_30_gram3182_run0 :=
  box27686_30_gram3182_run0_eq

private def box27686_30_gram3182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3182_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram3182_left : Option (Grid 12) := box27686_30_gram3182_leftRows.map Grid.ofRows
private theorem box27686_30_gram3182_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3182_run0 0 0 1 10 (108467895340888) false = box27686_30_gram3182_left := by decide +kernel

private def box27686_30_gram3182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3182_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram3182_right : Option (Grid 12) := box27686_30_gram3182_rightRows.map Grid.ofRows
private theorem box27686_30_gram3182_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3182_run0 0 0 1 10 (108467895340888) true = box27686_30_gram3182_right := by decide +kernel

private def box27686_30_gram3183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3182_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_30_gram3183_run0 : Option (Grid 12) := box27686_30_gram3183_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3183_run0_eq : (box27686_30_gram3182_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_30_gram3183_run0 := by decide +kernel

private theorem box27686_30_gram3183_run : box27686_30_gram3182_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_30_gram3183_run0 :=
  box27686_30_gram3183_run0_eq

private def box27686_30_gram3183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3183_run0 0 0 1 7 (-40633947157329) false).map Grid.toRows)
private def box27686_30_gram3183_left : Option (Grid 12) := box27686_30_gram3183_leftRows.map Grid.ofRows
private theorem box27686_30_gram3183_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3183_run0 0 0 1 7 (-40633947157329) false = box27686_30_gram3183_left := by decide +kernel

private def box27686_30_gram3183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3183_run0 0 0 1 7 (-40633947157329) true).map Grid.toRows)
private def box27686_30_gram3183_right : Option (Grid 12) := box27686_30_gram3183_rightRows.map Grid.ofRows
private theorem box27686_30_gram3183_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3183_run0 0 0 1 7 (-40633947157329) true = box27686_30_gram3183_right := by decide +kernel

private def box27686_30_gram3184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3183_left.bind (run row27686Orientation.signs 32 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130321061a58173807376a2a621615287a152a1a271527140519541973150312130321084a791439043547153715431213043a787a3a07375a1a471a37132717031))).map Grid.toRows)
private def box27686_30_gram3184_run0 : Option (Grid 12) := box27686_30_gram3184_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3184_run0_eq : (box27686_30_gram3183_left.bind (run row27686Orientation.signs 32 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130321061a58173807376a2a621615287a152a1a271527140519541973150312130321084a791439043547153715431213043a787a3a07375a1a471a37132717031)) = box27686_30_gram3184_run0 := by decide +kernel

private def box27686_30_gram3184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3184_run0.bind (run row27686Orientation.signs 22 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130))).map Grid.toRows)
private def box27686_30_gram3184_run32 : Option (Grid 12) := box27686_30_gram3184_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3184_run32_eq : (box27686_30_gram3184_run0.bind (run row27686Orientation.signs 22 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130)) = box27686_30_gram3184_run32 := by decide +kernel

private theorem box27686_30_gram3184_run : box27686_30_gram3183_left.bind (run row27686Orientation.signs 54 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130321061a58173807376a2a621615287a152a1a271527140519541973150312130321084a791439043547153715431213043a787a3a07375a1a471a37132717031) = box27686_30_gram3184_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130321061a58173807376a2a621615287a152a1a271527140519541973150312130321084a791439043547153715431213043a787a3a07375a1a471a37132717031 box27686_30_gram3184_run0_eq (box27686_30_gram3184_run32_eq)

def box27686_30_gram3184 : Tree 12 := .close 54 0x826182a086b996b898b69675617581738671a27176219840213032106175807387a1762184a0849098402130321061a58173807376a2a621615287a152a1a271527140519541973150312130321084a791439043547153715431213043a787a3a07375a1a471a37132717031
private theorem box27686_30_gram3184_checked : box27686_30_gram3184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3183_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3184_run (by decide +kernel)

private def box27686_30_gram3185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3183_right.bind (run row27686Orientation.signs 5 0xa94187a175a1a471a271))).map Grid.toRows)
private def box27686_30_gram3185_run0 : Option (Grid 12) := box27686_30_gram3185_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3185_run0_eq : (box27686_30_gram3183_right.bind (run row27686Orientation.signs 5 0xa94187a175a1a471a271)) = box27686_30_gram3185_run0 := by decide +kernel

private theorem box27686_30_gram3185_run : box27686_30_gram3183_right.bind (run row27686Orientation.signs 5 0xa94187a175a1a471a271) = box27686_30_gram3185_run0 :=
  box27686_30_gram3185_run0_eq

private def box27686_30_gram3185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3185_run0 0 0 3 7 (121527147200873) false).map Grid.toRows)
private def box27686_30_gram3185_left : Option (Grid 12) := box27686_30_gram3185_leftRows.map Grid.ofRows
private theorem box27686_30_gram3185_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3185_run0 0 0 3 7 (121527147200873) false = box27686_30_gram3185_left := by decide +kernel

private def box27686_30_gram3185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3185_run0 0 0 3 7 (121527147200873) true).map Grid.toRows)
private def box27686_30_gram3185_right : Option (Grid 12) := box27686_30_gram3185_rightRows.map Grid.ofRows
private theorem box27686_30_gram3185_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3185_run0 0 0 3 7 (121527147200873) true = box27686_30_gram3185_right := by decide +kernel

private def box27686_30_gram3186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3185_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586719731762198306175762182a0914390437692615252a19571a271527197419731923192a04390a9402130914390434031327043a732a7a0738073a072a3717031))).map Grid.toRows)
private def box27686_30_gram3186_run0 : Option (Grid 12) := box27686_30_gram3186_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3186_run0_eq : (box27686_30_gram3185_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586719731762198306175762182a0914390437692615252a19571a271527197419731923192a04390a9402130914390434031327043a732a7a0738073a072a3717031)) = box27686_30_gram3186_run0 := by decide +kernel

private def box27686_30_gram3186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3186_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671))).map Grid.toRows)
private def box27686_30_gram3186_run32 : Option (Grid 12) := box27686_30_gram3186_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3186_run32_eq : (box27686_30_gram3186_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6967561758671)) = box27686_30_gram3186_run32 := by decide +kernel

private theorem box27686_30_gram3186_run : box27686_30_gram3185_left.bind (run row27686Orientation.signs 41 0x81628132826186b996b898b69675617586719731762198306175762182a0914390437692615252a19571a271527197419731923192a04390a9402130914390434031327043a732a7a0738073a072a3717031) = box27686_30_gram3186_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b898b69675617586719731762198306175762182a0914390437692615252a19571a271527197419731923192a04390a9402130914390434031327043a732a7a0738073a072a3717031 box27686_30_gram3186_run0_eq (box27686_30_gram3186_run32_eq)

def box27686_30_gram3186 : Tree 12 := .close 41 0x81628132826186b996b898b69675617586719731762198306175762182a0914390437692615252a19571a271527197419731923192a04390a9402130914390434031327043a732a7a0738073a072a3717031
private theorem box27686_30_gram3186_checked : box27686_30_gram3186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3185_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3186_run (by decide +kernel)

private def box27686_30_gram3187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3185_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867176216175762121307692615252a1957152719731923192a03270a9409830213032a74093a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_30_gram3187_run0 : Option (Grid 12) := box27686_30_gram3187_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3187_run0_eq : (box27686_30_gram3185_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867176216175762121307692615252a1957152719731923192a03270a9409830213032a74093a07380739143a072a37143717031)) = box27686_30_gram3187_run0 := by decide +kernel

private theorem box27686_30_gram3187_run : box27686_30_gram3185_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867176216175762121307692615252a1957152719731923192a03270a9409830213032a74093a07380739143a072a37143717031) = box27686_30_gram3187_run0 :=
  box27686_30_gram3187_run0_eq

def box27686_30_gram3187 : Tree 12 := .close 30 0x86b996b898b69675867176216175762121307692615252a1957152719731923192a03270a9409830213032a74093a07380739143a072a37143717031
private theorem box27686_30_gram3187_checked : box27686_30_gram3187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3185_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3187_run (by decide +kernel)

def box27686_30_gram3185 : Tree 12 := .split 5 0xa94187a175a1a471a271 3 7 (121527147200873) box27686_30_gram3186 box27686_30_gram3187
private theorem box27686_30_gram3185_checked : box27686_30_gram3185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3183_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3185_run box27686_30_gram3185_left_eq box27686_30_gram3185_right_eq box27686_30_gram3186_checked box27686_30_gram3187_checked

def box27686_30_gram3183 : Tree 12 := .split 1 0xa051 1 7 (-40633947157329) box27686_30_gram3184 box27686_30_gram3185
private theorem box27686_30_gram3183_checked : box27686_30_gram3183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3182_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3183_run box27686_30_gram3183_left_eq box27686_30_gram3183_right_eq box27686_30_gram3184_checked box27686_30_gram3185_checked

private def box27686_30_gram3188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3182_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371))).map Grid.toRows)
private def box27686_30_gram3188_run0 : Option (Grid 12) := box27686_30_gram3188_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3188_run0_eq : (box27686_30_gram3182_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371)) = box27686_30_gram3188_run0 := by decide +kernel

private theorem box27686_30_gram3188_run : box27686_30_gram3182_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371) = box27686_30_gram3188_run0 :=
  box27686_30_gram3188_run0_eq

private def box27686_30_gram3188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3188_run0 0 0 1 7 (-40633947157329) false).map Grid.toRows)
private def box27686_30_gram3188_left : Option (Grid 12) := box27686_30_gram3188_leftRows.map Grid.ofRows
private theorem box27686_30_gram3188_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3188_run0 0 0 1 7 (-40633947157329) false = box27686_30_gram3188_left := by decide +kernel

private def box27686_30_gram3188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3188_run0 0 0 1 7 (-40633947157329) true).map Grid.toRows)
private def box27686_30_gram3188_right : Option (Grid 12) := box27686_30_gram3188_rightRows.map Grid.ofRows
private theorem box27686_30_gram3188_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3188_run0 0 0 1 7 (-40633947157329) true = box27686_30_gram3188_right := by decide +kernel

private def box27686_30_gram3189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3188_left.bind (run row27686Orientation.signs 32 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0213032109143904376a2615252a19571a27152714351a05140519541973150312130321080739143547153715431213084a743a787a375a1a471a37132717031))).map Grid.toRows)
private def box27686_30_gram3189_run0 : Option (Grid 12) := box27686_30_gram3189_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3189_run0_eq : (box27686_30_gram3188_left.bind (run row27686Orientation.signs 32 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0213032109143904376a2615252a19571a27152714351a05140519541973150312130321080739143547153715431213084a743a787a375a1a471a37132717031)) = box27686_30_gram3189_run0 := by decide +kernel

private def box27686_30_gram3189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3189_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0))).map Grid.toRows)
private def box27686_30_gram3189_run32 : Option (Grid 12) := box27686_30_gram3189_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3189_run32_eq : (box27686_30_gram3189_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0)) = box27686_30_gram3189_run32 := by decide +kernel

private def box27686_30_gram3189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3189_run32.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_30_gram3189_run64 : Option (Grid 12) := box27686_30_gram3189_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3189_run64_eq : (box27686_30_gram3189_run32.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_30_gram3189_run64 := by decide +kernel

private theorem box27686_30_gram3189_run : box27686_30_gram3188_left.bind (run row27686Orientation.signs 66 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0213032109143904376a2615252a19571a27152714351a05140519541973150312130321080739143547153715431213084a743a787a375a1a471a37132717031) = box27686_30_gram3189_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0213032109143904376a2615252a19571a27152714351a05140519541973150312130321080739143547153715431213084a743a787a375a1a471a37132717031 box27686_30_gram3189_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0 box27686_30_gram3189_run32_eq (box27686_30_gram3189_run64_eq))

def box27686_30_gram3189 : Tree 12 := .close 66 0x862186b996b898b681a2967182618621762186b996b898b661a5a671967182618621762182a086b9967561758043a27176216175762198402130321061a59731a62184a0213032109143904376a2615252a19571a27152714351a05140519541973150312130321080739143547153715431213084a743a787a375a1a471a37132717031
private theorem box27686_30_gram3189_checked : box27686_30_gram3189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3188_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3189_run (by decide +kernel)

private def box27686_30_gram3190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3188_right.bind (run row27686Orientation.signs 32 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a051503176212130321021a7807390437692615287a152a1a9715371a271527197419731923192a0a940213032a7a97487a34093a0739143a07275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_30_gram3190_run0 : Option (Grid 12) := box27686_30_gram3190_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3190_run0_eq : (box27686_30_gram3188_right.bind (run row27686Orientation.signs 32 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a051503176212130321021a7807390437692615287a152a1a9715371a271527197419731923192a0a940213032a7a97487a34093a0739143a07275a1a471a3714371a2717031)) = box27686_30_gram3190_run0 := by decide +kernel

private def box27686_30_gram3190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3190_run0.bind (run row27686Orientation.signs 25 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a05150317621))).map Grid.toRows)
private def box27686_30_gram3190_run32 : Option (Grid 12) := box27686_30_gram3190_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3190_run32_eq : (box27686_30_gram3190_run0.bind (run row27686Orientation.signs 25 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a05150317621)) = box27686_30_gram3190_run32 := by decide +kernel

private theorem box27686_30_gram3190_run : box27686_30_gram3188_right.bind (run row27686Orientation.signs 57 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a051503176212130321021a7807390437692615287a152a1a9715371a271527197419731923192a0a940213032a7a97487a34093a0739143a07275a1a471a3714371a2717031) = box27686_30_gram3190_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a051503176212130321021a7807390437692615287a152a1a9715371a271527197419731923192a0a940213032a7a97487a34093a0739143a07275a1a471a3714371a2717031 box27686_30_gram3190_run0_eq (box27686_30_gram3190_run32_eq)

def box27686_30_gram3190 : Tree 12 := .close 57 0xa382a372a2718261321086b996b821a798b69675617586719571a271762198a082a02130321021a76175a271a051503176212130321021a7807390437692615287a152a1a9715371a271527197419731923192a0a940213032a7a97487a34093a0739143a07275a1a471a3714371a2717031
private theorem box27686_30_gram3190_checked : box27686_30_gram3190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3188_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3190_run (by decide +kernel)

def box27686_30_gram3188 : Tree 12 := .split 5 0x21303210213032a7a371 1 7 (-40633947157329) box27686_30_gram3189 box27686_30_gram3190
private theorem box27686_30_gram3188_checked : box27686_30_gram3188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3182_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3188_run box27686_30_gram3188_left_eq box27686_30_gram3188_right_eq box27686_30_gram3189_checked box27686_30_gram3190_checked

def box27686_30_gram3182 : Tree 12 := .split 2 0x50737031 1 10 (108467895340888) box27686_30_gram3183 box27686_30_gram3188
private theorem box27686_30_gram3182_checked : box27686_30_gram3182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3181_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3182_run box27686_30_gram3182_left_eq box27686_30_gram3182_right_eq box27686_30_gram3183_checked box27686_30_gram3188_checked

private def box27686_30_gram3191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3181_right.bind (run row27686Orientation.signs 15 0x213032102130321021303210213032102130827380735073327187317031))).map Grid.toRows)
private def box27686_30_gram3191_run0 : Option (Grid 12) := box27686_30_gram3191_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3191_run0_eq : (box27686_30_gram3181_right.bind (run row27686Orientation.signs 15 0x213032102130321021303210213032102130827380735073327187317031)) = box27686_30_gram3191_run0 := by decide +kernel

private theorem box27686_30_gram3191_run : box27686_30_gram3181_right.bind (run row27686Orientation.signs 15 0x213032102130321021303210213032102130827380735073327187317031) = box27686_30_gram3191_run0 :=
  box27686_30_gram3191_run0_eq

private def box27686_30_gram3191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3191_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram3191_left : Option (Grid 12) := box27686_30_gram3191_leftRows.map Grid.ofRows
private theorem box27686_30_gram3191_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3191_run0 0 0 1 10 (108467895340888) false = box27686_30_gram3191_left := by decide +kernel

private def box27686_30_gram3191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3191_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram3191_right : Option (Grid 12) := box27686_30_gram3191_rightRows.map Grid.ofRows
private theorem box27686_30_gram3191_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3191_run0 0 0 1 10 (108467895340888) true = box27686_30_gram3191_right := by decide +kernel

private def box27686_30_gram3192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3191_left.bind (run row27686Orientation.signs 32 0xa09898b6a082a971967186718261762186b996b8967561758671957176216175762161a5a62161a59783a621a980983061a580739143904376a287a1a62143a787a2a372615275a182a152a1a471a271a051))).map Grid.toRows)
private def box27686_30_gram3192_run0 : Option (Grid 12) := box27686_30_gram3192_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3192_run0_eq : (box27686_30_gram3191_left.bind (run row27686Orientation.signs 32 0xa09898b6a082a971967186718261762186b996b8967561758671957176216175762161a5a62161a59783a621a980983061a580739143904376a287a1a62143a787a2a372615275a182a152a1a471a271a051)) = box27686_30_gram3192_run0 := by decide +kernel

private def box27686_30_gram3192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3192_run0.bind (run row27686Orientation.signs 9 0xa09898b6a082a971967186718261762186b9))).map Grid.toRows)
private def box27686_30_gram3192_run32 : Option (Grid 12) := box27686_30_gram3192_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3192_run32_eq : (box27686_30_gram3192_run0.bind (run row27686Orientation.signs 9 0xa09898b6a082a971967186718261762186b9)) = box27686_30_gram3192_run32 := by decide +kernel

private theorem box27686_30_gram3192_run : box27686_30_gram3191_left.bind (run row27686Orientation.signs 41 0xa09898b6a082a971967186718261762186b996b8967561758671957176216175762161a5a62161a59783a621a980983061a580739143904376a287a1a62143a787a2a372615275a182a152a1a471a271a051) = box27686_30_gram3192_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa09898b6a082a971967186718261762186b996b8967561758671957176216175762161a5a62161a59783a621a980983061a580739143904376a287a1a62143a787a2a372615275a182a152a1a471a271a051 box27686_30_gram3192_run0_eq (box27686_30_gram3192_run32_eq)

def box27686_30_gram3192 : Tree 12 := .close 41 0xa09898b6a082a971967186718261762186b996b8967561758671957176216175762161a5a62161a59783a621a980983061a580739143904376a287a1a62143a787a2a372615275a182a152a1a471a271a051
private theorem box27686_30_gram3192_checked : box27686_30_gram3192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3191_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3192_run (by decide +kernel)

private def box27686_30_gram3193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3191_right.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043a372a27140515431762143902130321043a776a2a372615252a1a2714031a62182a08230213043a732a7a0735073a372615275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_30_gram3193_run0 : Option (Grid 12) := box27686_30_gram3193_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3193_run0_eq : (box27686_30_gram3191_right.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043a372a27140515431762143902130321043a776a2a372615252a1a2714031a62182a08230213043a732a7a0735073a372615275a154a152a1a471a371a271a051)) = box27686_30_gram3193_run0 := by decide +kernel

private def box27686_30_gram3193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3193_run0.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043))).map Grid.toRows)
private def box27686_30_gram3193_run32 : Option (Grid 12) := box27686_30_gram3193_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3193_run32_eq : (box27686_30_gram3193_run0.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043)) = box27686_30_gram3193_run32 := by decide +kernel

private def box27686_30_gram3193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3193_run32.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a5))).map Grid.toRows)
private def box27686_30_gram3193_run64 : Option (Grid 12) := box27686_30_gram3193_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3193_run64_eq : (box27686_30_gram3193_run32.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a5)) = box27686_30_gram3193_run64 := by decide +kernel

private def box27686_30_gram3193_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3193_run64.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621))).map Grid.toRows)
private def box27686_30_gram3193_run96 : Option (Grid 12) := box27686_30_gram3193_run96Rows.map Grid.ofRows
private theorem box27686_30_gram3193_run96_eq : (box27686_30_gram3193_run64.bind (run row27686Orientation.signs 32 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621)) = box27686_30_gram3193_run96 := by decide +kernel

private def box27686_30_gram3193_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3193_run96.bind (run row27686Orientation.signs 5 0xa372a281826182a086b9))).map Grid.toRows)
private def box27686_30_gram3193_run128 : Option (Grid 12) := box27686_30_gram3193_run128Rows.map Grid.ofRows
private theorem box27686_30_gram3193_run128_eq : (box27686_30_gram3193_run96.bind (run row27686Orientation.signs 5 0xa372a281826182a086b9)) = box27686_30_gram3193_run128 := by decide +kernel

private theorem box27686_30_gram3193_run : box27686_30_gram3191_right.bind (run row27686Orientation.signs 133 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043a372a27140515431762143902130321043a776a2a372615252a1a2714031a62182a08230213043a732a7a0735073a372615275a154a152a1a471a371a271a051) = box27686_30_gram3193_run128 :=
  run_from_eq row27686Orientation.signs 32 101 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043a372a27140515431762143902130321043a776a2a372615252a1a2714031a62182a08230213043a732a7a0735073a372615275a154a152a1a471a371a271a051 box27686_30_gram3193_run0_eq (run_from_eq row27686Orientation.signs 32 69 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043 box27686_30_gram3193_run32_eq (run_from_eq row27686Orientation.signs 32 37 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a5 box27686_30_gram3193_run64_eq (run_from_eq row27686Orientation.signs 32 5 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621 box27686_30_gram3193_run96_eq (box27686_30_gram3193_run128_eq))))

def box27686_30_gram3193 : Tree 12 := .close 133 0xa372a281826182a086b996b898b661a58193807387a281a2a6719671826197318621762198a02130321086b996b898b661a5a073807391439043a372a971a67196718261a94197318621762198a043902130321086b996b843a798b661a587a3a073807391439043a37282a1a971a6719671a271a941973140318621762198a043902130321043a761a587a3a073807391439043a37282a1a971a671a271a94197314031762143902130321043a7617587a391439043a372a2714031762143902130321043a761759043a372a27140515431762143902130321043a776a2a372615252a1a2714031a62182a08230213043a732a7a0735073a372615275a154a152a1a471a371a271a051
private theorem box27686_30_gram3193_checked : box27686_30_gram3193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3191_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3193_run (by decide +kernel)

def box27686_30_gram3191 : Tree 12 := .split 15 0x213032102130321021303210213032102130827380735073327187317031 1 10 (108467895340888) box27686_30_gram3192 box27686_30_gram3193
private theorem box27686_30_gram3191_checked : box27686_30_gram3191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3181_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3191_run box27686_30_gram3191_left_eq box27686_30_gram3191_right_eq box27686_30_gram3192_checked box27686_30_gram3193_checked

def box27686_30_gram3181 : Tree 12 := .split 0 0x0 3 7 (127392946700546) box27686_30_gram3182 box27686_30_gram3191
private theorem box27686_30_gram3181_checked : box27686_30_gram3181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3177_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3181_run box27686_30_gram3181_left_eq box27686_30_gram3181_right_eq box27686_30_gram3182_checked box27686_30_gram3191_checked

def box27686_30_gram3177 : Tree 12 := .split 1 0x75a1 1 7 (-51391522361056) box27686_30_gram3178 box27686_30_gram3181
theorem box27686_30_gram3177_checked : box27686_30_gram3177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3157_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3177_run box27686_30_gram3177_left_eq box27686_30_gram3177_right_eq box27686_30_gram3178_checked box27686_30_gram3181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
